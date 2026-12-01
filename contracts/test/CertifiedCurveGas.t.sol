// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {PoolManager} from "@uniswap/v4-core/PoolManager.sol";
import {IHooks} from "@uniswap/v4-core/interfaces/IHooks.sol";
import {PoolKey} from "@uniswap/v4-core/types/PoolKey.sol";
import {Currency} from "@uniswap/v4-core/types/Currency.sol";
import {BalanceDelta, BalanceDeltaLibrary} from "@uniswap/v4-core/types/BalanceDelta.sol";
import {SwapParams} from "@uniswap/v4-core/types/PoolOperation.sol";
import {BernsteinCert} from "../src/BernsteinCert.sol";
import {CertifiedCurveHook} from "../src/CertifiedCurveHook.sol";
import {SAVFee} from "../src/SAVFee.sol";
import {SAVSwapRouter} from "../src/SAVSwapRouter.sol";

contract CurveGasToken {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    function mint(address to, uint256 amount) external { balanceOf[to] += amount; }
    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }
    function transfer(address to, uint256 amount) external returns (bool) {
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }
    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 approved = allowance[from][msg.sender];
        if (approved != type(uint256).max) allowance[from][msg.sender] = approved - amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

/// @notice Full PoolManager + router + hook swap gas for the certified degree-12
/// constant-product benchmark. Run with `forge test --match-contract CertifiedCurveGasBenchmark -vvvv`.
contract CertifiedCurveGasBenchmark {
    using BalanceDeltaLibrary for BalanceDelta;

    uint256 private constant W = 1 << 40;
    uint256 private constant SWAP_AMOUNT = 100_000_000;
    uint256 private constant FEE_NUMERATOR = 3;
    uint256 private constant FEE_DENOMINATOR = 1000;

    event FullSwapGas(string mode, uint256 gasUsed, uint256 grossInput, uint256 output, uint256 startX);

    PoolManager private manager;
    SAVSwapRouter private router;
    CertifiedCurveHook private hook;
    CurveGasToken private token0;
    CurveGasToken private token1;
    PoolKey private key;

    function setUp() public {
        manager = new PoolManager(address(this));
        router = new SAVSwapRouter(manager);
        CurveGasToken first = new CurveGasToken();
        CurveGasToken second = new CurveGasToken();
        if (address(first) < address(second)) {
            token0 = first;
            token1 = second;
        } else {
            token0 = second;
            token1 = first;
        }

        BernsteinCert.Piece[] memory pieces = new BernsteinCert.Piece[](1);
        int256[] memory controls = new int256[](13);
        controls[0] = 2199023128249;
        controls[1] = 1832523053403;
        controls[2] = 1599255552767;
        controls[3] = 1419555963683;
        controls[4] = 1283133355948;
        controls[5] = 1168631929285;
        controls[6] = 1077066654310;
        controls[7] = 996981347815;
        controls[8] = 929968528904;
        controls[9] = 870900181131;
        controls[10] = 819404819605;
        controls[11] = 773728476819;
        controls[12] = 733007825349;
        pieces[0] = BernsteinCert.Piece(549755813888, 1649267441664, controls);
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 61080977205,
            mDenominator: 137438953472,
            maxNumerator: 549750112269,
            maxDenominator: 137438953472,
            requireConvex: true
        });

        bytes memory initCode = abi.encodePacked(
            type(CertifiedCurveHook).creationCode,
            abi.encode(
                manager,
                Currency.wrap(address(token0)),
                Currency.wrap(address(token1)),
                pieces,
                bounds,
                uint16(40),
                uint16(8),
                FEE_NUMERATOR,
                FEE_DENOMINATOR
            )
        );
        hook = _deployAtHookAddress(initCode);
        key = PoolKey({
            currency0: Currency.wrap(address(token0)),
            currency1: Currency.wrap(address(token1)),
            fee: 0,
            tickSpacing: 60,
            hooks: IHooks(address(hook))
        });
        manager.initialize(key, uint160(1 << 96));

        uint256 initialX = W;
        uint256 initialY = uint256(hook.curveValue(initialX)) + 1_000_000_000;
        token0.mint(address(hook), initialX);
        token1.mint(address(hook), initialY);
        token0.mint(address(this), 2 * SWAP_AMOUNT);
        token1.mint(address(this), 2 * SWAP_AMOUNT);
        hook.seedReserves(initialX, initialY);
        token0.approve(address(router), type(uint256).max);
        token1.approve(address(router), type(uint256).max);
    }

    function testGasDegree12ExactInputX() public {
        uint256 startX = hook.reserveX();
        uint256 beforeGas = gasleft();
        BalanceDelta delta = router.swap(
            key,
            SwapParams(true, -int256(SWAP_AMOUNT), 0),
            "",
            address(this),
            1
        );
        uint256 used = beforeGas - gasleft();
        _requireDelta(delta.amount0() < 0 && delta.amount1() > 0);
        emit FullSwapGas("exact-in-X", used, SWAP_AMOUNT, uint256(uint128(delta.amount1())), startX);
    }

    function testGasDegree12ExactInputYWithHint() public {
        uint256 startX = hook.reserveX();
        uint256 netY = SAVFee.net(SWAP_AMOUNT, FEE_NUMERATOR, FEE_DENOMINATOR);
        uint256 hint = _maxFeasibleXOut(netY);
        uint256 beforeGas = gasleft();
        BalanceDelta delta = router.swap(
            key,
            SwapParams(false, -int256(SWAP_AMOUNT), 0),
            abi.encode(hint),
            address(this),
            1
        );
        uint256 used = beforeGas - gasleft();
        _requireDelta(delta.amount1() < 0 && delta.amount0() > 0);
        emit FullSwapGas("exact-in-Y-hint", used, SWAP_AMOUNT, uint256(uint128(delta.amount0())), startX);
    }

    function testGasDegree12ExactInputYWithBisection() public {
        uint256 startX = hook.reserveX();
        uint256 beforeGas = gasleft();
        BalanceDelta delta = router.swap(
            key,
            SwapParams(false, -int256(SWAP_AMOUNT), 0),
            "",
            address(this),
            1
        );
        uint256 used = beforeGas - gasleft();
        _requireDelta(delta.amount1() < 0 && delta.amount0() > 0);
        emit FullSwapGas("exact-in-Y-bisection", used, SWAP_AMOUNT, uint256(uint128(delta.amount0())), startX);
    }

    function testGasDegree12ExactOutputY() public {
        uint256 startX = hook.reserveX();
        uint256 beforeGas = gasleft();
        BalanceDelta delta = router.swap(
            key,
            SwapParams(true, int256(SWAP_AMOUNT), 0),
            "",
            address(this),
            2 * SWAP_AMOUNT
        );
        uint256 used = beforeGas - gasleft();
        _requireDelta(delta.amount0() < 0 && delta.amount1() > 0);
        emit FullSwapGas("exact-out-Y", used, uint256(-int256(delta.amount0())), SWAP_AMOUNT, startX);
    }

    function testGasDegree12ExactOutputX() public {
        uint256 startX = hook.reserveX();
        uint256 beforeGas = gasleft();
        BalanceDelta delta = router.swap(
            key,
            SwapParams(false, int256(SWAP_AMOUNT), 0),
            "",
            address(this),
            2 * SWAP_AMOUNT
        );
        uint256 used = beforeGas - gasleft();
        _requireDelta(delta.amount1() < 0 && delta.amount0() > 0);
        emit FullSwapGas("exact-out-X", used, uint256(-int256(delta.amount1())), SWAP_AMOUNT, startX);
    }

    function testGasStableSwapDegree12ExactInputX() public {
        BernsteinCert.Piece[] memory pieces = _stableSwapPieces();
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 68121557493,
            mDenominator: 68719476736,
            maxNumerator: 69327276975,
            maxDenominator: 68719476736,
            requireConvex: true
        });
        (CertifiedCurveHook stableHook, PoolKey memory stableKey) =
            _deployAdditionalPool(pieces, bounds, W, 1_000_000_000);

        uint256 startX = stableHook.reserveX();
        uint256 beforeGas = gasleft();
        BalanceDelta delta = router.swap(
            stableKey,
            SwapParams(true, -int256(SWAP_AMOUNT), 0),
            "",
            address(this),
            1
        );
        uint256 used = beforeGas - gasleft();
        _requireDelta(delta.amount0() < 0 && delta.amount1() > 0);
        emit FullSwapGas("stableswap-d12-exact-in-X", used, SWAP_AMOUNT, uint256(uint128(delta.amount1())), startX);
    }

    function testGasPiecewiseConstantProductDegree12ExactInputXCrossesJoin() public {
        BernsteinCert.Piece[] memory pieces = _splitConstantProductPieces();
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 1,
            mDenominator: 3,
            maxNumerator: 5,
            maxDenominator: 1,
            requireConvex: true
        });
        uint256 initialX = W - SWAP_AMOUNT / 2;
        (CertifiedCurveHook piecewiseHook, PoolKey memory piecewiseKey) =
            _deployAdditionalPool(pieces, bounds, initialX, 1_000_000_000);

        uint256 startX = piecewiseHook.reserveX();
        uint256 beforeGas = gasleft();
        BalanceDelta delta = router.swap(
            piecewiseKey,
            SwapParams(true, -int256(SWAP_AMOUNT), 0),
            "",
            address(this),
            1
        );
        uint256 used = beforeGas - gasleft();
        _requireDelta(delta.amount0() < 0 && delta.amount1() > 0);
        require(startX < W && piecewiseHook.reserveX() > W, "swap did not cross piece join");
        emit FullSwapGas(
            "constant-product-d12-two-piece-cross-join-exact-in-X",
            used,
            SWAP_AMOUNT,
            uint256(uint128(delta.amount1())),
            startX
        );
    }

    function _deployAdditionalPool(
        BernsteinCert.Piece[] memory pieces,
        BernsteinCert.SlopeBounds memory bounds,
        uint256 initialX,
        uint256 slack
    ) private returns (CertifiedCurveHook additionalHook, PoolKey memory additionalKey) {
        bytes memory initCode = abi.encodePacked(
            type(CertifiedCurveHook).creationCode,
            abi.encode(
                manager,
                Currency.wrap(address(token0)),
                Currency.wrap(address(token1)),
                pieces,
                bounds,
                uint16(40),
                uint16(8),
                FEE_NUMERATOR,
                FEE_DENOMINATOR
            )
        );
        additionalHook = _deployAtHookAddress(initCode);
        additionalKey = PoolKey({
            currency0: Currency.wrap(address(token0)),
            currency1: Currency.wrap(address(token1)),
            fee: 0,
            tickSpacing: 60,
            hooks: IHooks(address(additionalHook))
        });
        manager.initialize(additionalKey, uint160(1 << 96));

        uint256 initialY = uint256(additionalHook.curveValue(initialX)) + slack;
        token0.mint(address(additionalHook), initialX);
        token1.mint(address(additionalHook), initialY);
        additionalHook.seedReserves(initialX, initialY);
    }

    function _stableSwapPieces() private pure returns (BernsteinCert.Piece[] memory pieces) {
        pieces = new BernsteinCert.Piece[](1);
        int256[] memory controls = new int256[](13);
        controls[0] = 1651091861175;
        controls[1] = 1558655491875;
        controls[2] = 1466562276729;
        controls[3] = 1374617251023;
        controls[4] = 1282798171332;
        controls[5] = 1191054933019;
        controls[6] = 1099399085142;
        controls[7] = 1007803503938;
        controls[8] = 916294136270;
        controls[9] = 824862077699;
        controls[10] = 733552988048;
        controls[11] = 642393042368;
        controls[12] = 551564299044;
        pieces[0] = BernsteinCert.Piece(549755813888, 1649267441664, controls);
    }

    function _splitConstantProductPieces() private pure returns (BernsteinCert.Piece[] memory pieces) {
        pieces = new BernsteinCert.Piece[](2);
        int256[] memory left = new int256[](13);
        left[0] = 2199023128249;
        left[1] = 2015773090826;
        left[2] = 1865831196956;
        left[3] = 1739239363805;
        left[4] = 1630375366821;
        left[5] = 1535439133400;
        left[6] = 1451718321610;
        left[7] = 1377210122971;
        left[8] = 1310390256202;
        left[9] = 1250069534808;
        left[10] = 1195302216486;
        left[11] = 1145324542340;
        left[12] = 1099511651074;

        int256[] memory right = new int256[](13);
        right[0] = 1099511651074;
        right[1] = 1053698759808;
        right[2] = 1012050651423;
        right[3] = 973942464624;
        right[4] = 938888235719;
        right[5] = 906497812809;
        right[6] = 876452144964;
        right[7] = 848485131536;
        right[8] = 822369993980;
        right[9] = 797913486969;
        right[10] = 774967399648;
        right[11] = 753368151084;
        right[12] = 733007825349;

        pieces[0] = BernsteinCert.Piece(549755813888, 1099511627776, left);
        pieces[1] = BernsteinCert.Piece(1099511627776, 1649267441664, right);
    }

    function _maxFeasibleXOut(uint256 netY) private view returns (uint256 lo) {
        uint256 hi = hook.reserveX() - 549755813888;
        uint256 threshold = uint256(hook.curveValue(hook.reserveX())) + netY;
        while (lo < hi) {
            uint256 mid = lo + (hi - lo + 1) / 2;
            if (uint256(hook.curveValue(hook.reserveX() - mid)) <= threshold) lo = mid;
            else hi = mid - 1;
        }
    }

    function _deployAtHookAddress(bytes memory initCode) private returns (CertifiedCurveHook deployed) {
        bytes32 initCodeHash = keccak256(initCode);
        bytes32 salt;
        address predicted;
        for (uint256 i; ; ++i) {
            salt = bytes32(i);
            predicted = address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), address(this), salt, initCodeHash)))));
            if ((uint160(predicted) & ((1 << 14) - 1)) == 0x2a88) break;
        }
        address created;
        assembly ("memory-safe") {
            created := create2(0, add(initCode, 0x20), mload(initCode), salt)
        }
        require(created == predicted, "CREATE2 deployment failed");
        deployed = CertifiedCurveHook(payable(created));
    }

    function _requireDelta(bool ok) private pure {
        require(ok, "unexpected swap balance delta");
    }
}
