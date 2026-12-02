// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "../../lib/v4-core/lib/openzeppelin-contracts/lib/forge-std/src/Test.sol";
import {PoolManager} from "@uniswap/v4-core/PoolManager.sol";
import {IHooks} from "@uniswap/v4-core/interfaces/IHooks.sol";
import {PoolKey} from "@uniswap/v4-core/types/PoolKey.sol";
import {Currency} from "@uniswap/v4-core/types/Currency.sol";
import {BalanceDelta, BalanceDeltaLibrary} from "@uniswap/v4-core/types/BalanceDelta.sol";
import {ModifyLiquidityParams, SwapParams} from "@uniswap/v4-core/types/PoolOperation.sol";
import {BernsteinCert} from "../src/BernsteinCert.sol";
import {CertifiedCurveHook} from "../src/CertifiedCurveHook.sol";
import {CertifiedCurveHookFactory} from "../src/CertifiedCurveHookFactory.sol";
import {SAVSwapRouter} from "../src/SAVSwapRouter.sol";

contract HookTestToken {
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

contract CertifiedCurveHookTest is Test {
    using BalanceDeltaLibrary for BalanceDelta;

    PoolManager manager;
    SAVSwapRouter router;
    CertifiedCurveHook hook;
    HookTestToken token0;
    HookTestToken token1;
    PoolKey key;

    function setUp() public {
        manager = new PoolManager(address(this));
        router = new SAVSwapRouter(manager);
        HookTestToken first = new HookTestToken();
        HookTestToken second = new HookTestToken();
        if (address(first) < address(second)) {
            token0 = first;
            token1 = second;
        } else {
            token0 = second;
            token1 = first;
        }

        BernsteinCert.Piece[] memory pieces = new BernsteinCert.Piece[](1);
        int256[] memory controls = new int256[](2);
        controls[0] = 1000;
        controls[1] = 500;
        pieces[0] = BernsteinCert.Piece({left: 0, right: 512, controls: controls});
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 1,
            mDenominator: 2,
            maxNumerator: 3,
            maxDenominator: 2,
            requireConvex: false
        });
        bytes memory initCode = abi.encodePacked(
            type(CertifiedCurveHook).creationCode,
            abi.encode(
                manager,
                Currency.wrap(address(token0)),
                Currency.wrap(address(token1)),
                pieces,
                bounds,
                uint16(9),
                uint16(2),
                uint256(1),
                uint256(100)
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
        token0.mint(address(this), 10_000);
        token1.mint(address(this), 10_000);
        token0.transfer(address(hook), 100);
        token1.transfer(address(hook), 1000);
        hook.seedReserves(100, 1000);
        token0.approve(address(router), type(uint256).max);
        token1.approve(address(router), type(uint256).max);
    }

    function testExactInputXForYSettlesThroughRouter() public {
        uint256 beforeY = token1.balanceOf(address(this));
        BalanceDelta delta = router.swap(
            key,
            SwapParams({zeroForOne: true, amountSpecified: -10, sqrtPriceLimitX96: 0}),
            "",
            address(this),
            1
        );
        assertEq(uint256(uint128(-delta.amount0())), 10);
        assertGt(token1.balanceOf(address(this)), beforeY);
        assertEq(hook.reserveX(), 110);
    }

    function testNativeLiquidityChangesAreDisabled() public {
        ModifyLiquidityParams memory params;

        vm.expectRevert(CertifiedCurveHook.LiquidityDisabled.selector);
        hook.beforeAddLiquidity(address(this), key, params, "");

        vm.expectRevert(CertifiedCurveHook.LiquidityDisabled.selector);
        hook.beforeRemoveLiquidity(address(this), key, params, "");
    }

    function testExactInputYForXVerifiesHintAndSettles() public {
        uint256 beforeX = token0.balanceOf(address(this));
        BalanceDelta delta = router.swap(
            key,
            SwapParams({zeroForOne: false, amountSpecified: -10, sqrtPriceLimitX96: 0}),
            abi.encode(uint256(10)),
            address(this),
            1
        );
        assertEq(uint256(uint128(-delta.amount1())), 10);
        assertGt(token0.balanceOf(address(this)), beforeX);
        assertEq(hook.reserveX(), 90);
    }

    function testExactOutputYForXInput() public {
        BalanceDelta delta = router.swap(
            key,
            SwapParams({zeroForOne: true, amountSpecified: 10, sqrtPriceLimitX96: 0}),
            "",
            address(this),
            20
        );
        assertEq(uint256(uint128(delta.amount1())), 10);
        assertGt(hook.reserveX(), 100);
    }

    function testExactOutputXForYInput() public {
        BalanceDelta delta = router.swap(
            key,
            SwapParams({zeroForOne: false, amountSpecified: 10, sqrtPriceLimitX96: 0}),
            "",
            address(this),
            20
        );
        assertEq(uint256(uint128(delta.amount0())), 10);
        assertEq(hook.reserveX(), 90);
    }

    function testPiecewiseSwapCrossesCertifiedJoin() public {
        (CertifiedCurveHook piecewiseHook, PoolKey memory piecewiseKey) = _seedPiecewisePool(250, 1000, 8, 2);
        uint256 slackBefore = 1000 - uint256(piecewiseHook.curveValue(250));
        router.swap(
            piecewiseKey,
            SwapParams({zeroForOne: true, amountSpecified: -20, sqrtPriceLimitX96: 0}),
            "",
            address(this),
            1
        );
        uint256 slackAfter = piecewiseHook.reserveY()
            - uint256(piecewiseHook.curveValue(piecewiseHook.reserveX()));
        assertGe(slackAfter, slackBefore);
        assertEq(piecewiseHook.reserveX(), 270);
    }

    function testFuzzPiecewiseSwapSequencePreservesSlackAcrossJoin(uint256 rawAmount) public {
        uint256 amount = rawAmount % 32 + 16;
        uint256 initialX = 256 - amount / 2;
        (CertifiedCurveHook piecewiseHook, PoolKey memory piecewiseKey) =
            _seedPiecewisePool(initialX, uint256(_piecewiseValue(initialX)) + 100, 8, 4);
        uint256 slack = piecewiseHook.reserveY() - uint256(piecewiseHook.curveValue(initialX));

        router.swap(piecewiseKey, SwapParams(true, -int256(amount), 0), "", address(this), 1);
        slack = _assertPiecewiseSlack(piecewiseHook, slack);
        assertGt(piecewiseHook.reserveX(), 256);

        router.swap(piecewiseKey, SwapParams(false, -int256(amount), 0), "", address(this), 1);
        slack = _assertPiecewiseSlack(piecewiseHook, slack);
        assertLt(piecewiseHook.reserveX(), 256);

        router.swap(piecewiseKey, SwapParams(true, int256(amount), 0), "", address(this), amount * 4);
        slack = _assertPiecewiseSlack(piecewiseHook, slack);
        assertGt(piecewiseHook.reserveX(), 256);

        uint256 xOut = amount / 2;
        router.swap(piecewiseKey, SwapParams(false, int256(xOut), 0), "", address(this), amount * 4);
        _assertPiecewiseSlack(piecewiseHook, slack);
    }

    function testFuzzLongThreePieceSwapWalkPreservesSlack(uint256 rawAmount) public {
        uint256 initialX = 250 + (rawAmount % 5);
        (CertifiedCurveHook threePieceHook, PoolKey memory threePieceKey) =
            _seedThreePiecePool(initialX, uint256(_threePieceValue(initialX)) + 500);
        uint256 slack =
            threePieceHook.reserveY() - uint256(threePieceHook.curveValue(initialX));
        bool crossedRightJoin;
        bool crossedBackOverJoin;

        for (uint256 i; i < 8; ++i) {
            uint256 amount = 8 + ((rawAmount >> (i * 8)) % 5);
            router.swap(threePieceKey, SwapParams(true, -int256(amount), 0), "", address(this), 1);
            slack = _assertPiecewiseSlack(threePieceHook, slack);
            crossedRightJoin = crossedRightJoin || threePieceHook.reserveX() > 256;

            router.swap(threePieceKey, SwapParams(false, -int256(amount), 0), "", address(this), 1);
            slack = _assertPiecewiseSlack(threePieceHook, slack);
            crossedBackOverJoin = crossedBackOverJoin || threePieceHook.reserveX() < 256;

            uint256 yOut = amount / 2;
            router.swap(threePieceKey, SwapParams(true, int256(yOut), 0), "", address(this), amount * 4);
            slack = _assertPiecewiseSlack(threePieceHook, slack);

            uint256 xOut = amount / 2;
            router.swap(threePieceKey, SwapParams(false, int256(xOut), 0), "", address(this), amount * 4);
            slack = _assertPiecewiseSlack(threePieceHook, slack);
        }
        assertTrue(crossedRightJoin && crossedBackOverJoin, "walk did not cross the piece join both ways");
    }

    function testFuzzQuadraticCurveLongSwapWalkPreservesSlack(uint256 rawAmount) public {
        uint256 initialX = 120 + (rawAmount % 17);
        (CertifiedCurveHook quadraticHook, PoolKey memory quadraticKey) =
            _seedQuadraticPool(initialX, 2_000);
        uint256 slack =
            quadraticHook.reserveY() - uint256(quadraticHook.curveValue(initialX));

        for (uint256 i; i < 12; ++i) {
            uint256 amount = 8 + ((rawAmount >> (i * 4)) % 5);
            router.swap(quadraticKey, SwapParams(true, -int256(amount), 0), "", address(this), 1);
            slack = _assertPiecewiseSlack(quadraticHook, slack);

            router.swap(quadraticKey, SwapParams(false, -int256(amount), 0), "", address(this), 1);
            slack = _assertPiecewiseSlack(quadraticHook, slack);

            uint256 yOut = amount / 2;
            router.swap(quadraticKey, SwapParams(true, int256(yOut), 0), "", address(this), amount * 4);
            slack = _assertPiecewiseSlack(quadraticHook, slack);

            uint256 xOut = amount / 2;
            router.swap(quadraticKey, SwapParams(false, int256(xOut), 0), "", address(this), amount * 4);
            slack = _assertPiecewiseSlack(quadraticHook, slack);
        }
    }

    function testFactoryMinesSaltDeploysHookAndForwardsSeeding() public {
        BernsteinCert.Piece[] memory pieces = new BernsteinCert.Piece[](1);
        int256[] memory controls = new int256[](2);
        controls[0] = 1000;
        controls[1] = 500;
        pieces[0] = BernsteinCert.Piece(0, 512, controls);
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 1,
            mDenominator: 2,
            maxNumerator: 3,
            maxDenominator: 2,
            requireConvex: false
        });
        CertifiedCurveHookFactory factory = new CertifiedCurveHookFactory();
        CertifiedCurveHookFactory.DeployParams memory params = CertifiedCurveHookFactory.DeployParams({
            manager: manager,
            currency0: Currency.wrap(address(token0)),
            currency1: Currency.wrap(address(token1)),
            pieces: pieces,
            bounds: bounds,
            parameterBits: 9,
            guardBits: 2,
            feeNumerator: 1,
            feeDenominator: 100
        });
        (bytes32 salt, address expected) = factory.findSalt(params, 100_000);
        CertifiedCurveHook factoryHook = factory.deploy(params, salt);
        assertEq(address(factoryHook), expected);
        assertEq(uint256(uint160(address(factoryHook))) & ((1 << 14) - 1), 0x2a88);

        PoolKey memory factoryKey = PoolKey({
            currency0: Currency.wrap(address(token0)),
            currency1: Currency.wrap(address(token1)),
            fee: 0,
            tickSpacing: 60,
            hooks: IHooks(address(factoryHook))
        });
        manager.initialize(factoryKey, uint160(1 << 96));
        token0.transfer(address(factoryHook), 100);
        token1.transfer(address(factoryHook), 1000);
        factory.seedReservesFor(factoryHook, 100, 1000);
        assertEq(factoryHook.reserveX(), 100);
        assertEq(factoryHook.reserveY(), 1000);
    }

    function _seedPiecewisePool(uint256 x, uint256 y, uint16 parameterBits, uint16 guardBits)
        private
        returns (CertifiedCurveHook piecewiseHook, PoolKey memory piecewiseKey)
    {
        BernsteinCert.Piece[] memory pieces = new BernsteinCert.Piece[](2);
        int256[] memory leftControls = new int256[](2);
        leftControls[0] = 1000;
        leftControls[1] = 872;
        int256[] memory rightControls = new int256[](2);
        rightControls[0] = 872;
        rightControls[1] = 680;
        pieces[0] = BernsteinCert.Piece(0, 256, leftControls);
        pieces[1] = BernsteinCert.Piece(256, 512, rightControls);
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 1,
            mDenominator: 2,
            maxNumerator: 3,
            maxDenominator: 2,
            requireConvex: false
        });
        bytes memory initCode = _hookInitCode(pieces, bounds, parameterBits, guardBits);
        piecewiseHook = _deployAtHookAddress(initCode);
        piecewiseKey = PoolKey({
            currency0: Currency.wrap(address(token0)),
            currency1: Currency.wrap(address(token1)),
            fee: 0,
            tickSpacing: 60,
            hooks: IHooks(address(piecewiseHook))
        });
        manager.initialize(piecewiseKey, uint160(1 << 96));
        token0.transfer(address(piecewiseHook), x);
        token1.transfer(address(piecewiseHook), y);
        piecewiseHook.seedReserves(x, y);
    }

    function _seedThreePiecePool(uint256 x, uint256 y)
        private
        returns (CertifiedCurveHook threePieceHook, PoolKey memory threePieceKey)
    {
        BernsteinCert.Piece[] memory pieces = new BernsteinCert.Piece[](3);
        int256[] memory first = new int256[](2);
        first[0] = 1600;
        first[1] = 1472;
        int256[] memory second = new int256[](2);
        second[0] = 1472;
        second[1] = 1376;
        int256[] memory third = new int256[](2);
        third[0] = 1376;
        third[1] = 1312;
        pieces[0] = BernsteinCert.Piece(0, 128, first);
        pieces[1] = BernsteinCert.Piece(128, 256, second);
        pieces[2] = BernsteinCert.Piece(256, 384, third);
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 1,
            mDenominator: 2,
            maxNumerator: 3,
            maxDenominator: 2,
            requireConvex: false
        });
        threePieceHook = _deployAtHookAddress(_hookInitCode(pieces, bounds, 9, 2));
        threePieceKey = PoolKey({
            currency0: Currency.wrap(address(token0)),
            currency1: Currency.wrap(address(token1)),
            fee: 0,
            tickSpacing: 60,
            hooks: IHooks(address(threePieceHook))
        });
        manager.initialize(threePieceKey, uint160(1 << 96));
        token0.transfer(address(threePieceHook), x);
        token1.transfer(address(threePieceHook), y);
        threePieceHook.seedReserves(x, y);
    }

    function _seedQuadraticPool(uint256 x, uint256 y)
        private
        returns (CertifiedCurveHook quadraticHook, PoolKey memory quadraticKey)
    {
        BernsteinCert.Piece[] memory pieces = new BernsteinCert.Piece[](1);
        int256[] memory controls = new int256[](3);
        controls[0] = 1600;
        controls[1] = 1440;
        controls[2] = 1344;
        pieces[0] = BernsteinCert.Piece(0, 256, controls);
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 1,
            mDenominator: 2,
            maxNumerator: 3,
            maxDenominator: 2,
            requireConvex: true
        });
        quadraticHook = _deployAtHookAddress(_hookInitCode(pieces, bounds, 8, 2));
        quadraticKey = PoolKey({
            currency0: Currency.wrap(address(token0)),
            currency1: Currency.wrap(address(token1)),
            fee: 0,
            tickSpacing: 60,
            hooks: IHooks(address(quadraticHook))
        });
        manager.initialize(quadraticKey, uint160(1 << 96));
        token0.transfer(address(quadraticHook), x);
        token1.transfer(address(quadraticHook), y);
        quadraticHook.seedReserves(x, y);
    }

    function testFuzzFourSwapDirectionsPreserveSlack(
        uint256 rawXIn,
        uint256 rawYIn,
        uint256 rawYOut,
        uint256 rawXOut
    ) public {
        uint256 slack = hook.reserveY() - uint256(hook.curveValue(hook.reserveX()));

        uint256 xIn = rawXIn % 128 + 1;
        router.swap(key, SwapParams(true, -int256(xIn), 0), "", address(this), 1);
        slack = _assertSlackDoesNotDecrease(slack);

        uint256 yIn = rawYIn % 96 + 1;
        router.swap(key, SwapParams(false, -int256(yIn), 0), "", address(this), 1);
        slack = _assertSlackDoesNotDecrease(slack);

        uint256 yOut = rawYOut % 64 + 1;
        router.swap(key, SwapParams(true, int256(yOut), 0), "", address(this), 256);
        slack = _assertSlackDoesNotDecrease(slack);

        uint256 maxXOut = hook.reserveX();
        if (maxXOut > 64) maxXOut = 64;
        uint256 xOut = rawXOut % maxXOut + 1;
        router.swap(key, SwapParams(false, int256(xOut), 0), "", address(this), 256);
        _assertSlackDoesNotDecrease(slack);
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

    function _hookInitCode(
        BernsteinCert.Piece[] memory pieces,
        BernsteinCert.SlopeBounds memory bounds,
        uint16 parameterBits,
        uint16 guardBits
    ) private view returns (bytes memory) {
        return abi.encodePacked(
            type(CertifiedCurveHook).creationCode,
            abi.encode(
                manager,
                Currency.wrap(address(token0)),
                Currency.wrap(address(token1)),
                pieces,
                bounds,
                parameterBits,
                guardBits,
                uint256(1),
                uint256(100)
            )
        );
    }

    function _assertSlackDoesNotDecrease(uint256 slackBefore) private returns (uint256 slackAfter) {
        uint256 x = hook.reserveX();
        uint256 y = hook.reserveY();
        slackAfter = y - uint256(hook.curveValue(x));
        assertGe(slackAfter, slackBefore);
        assertLe(x, 512);
    }

    function _assertPiecewiseSlack(CertifiedCurveHook piecewiseHook, uint256 slackBefore)
        private
        returns (uint256 slackAfter)
    {
        uint256 x = piecewiseHook.reserveX();
        uint256 y = piecewiseHook.reserveY();
        slackAfter = y - uint256(piecewiseHook.curveValue(x));
        assertGe(slackAfter, slackBefore);
        assertLe(x, 512);
    }

    function _piecewiseValue(uint256 x) private pure returns (int256) {
        if (x <= 256) return int256(1000 - (x * 128 / 256));
        return int256(872 - ((x - 256) * 192 / 256));
    }

    function _threePieceValue(uint256 x) private pure returns (int256) {
        if (x <= 128) return int256(1600 - x);
        if (x <= 256) return int256(1472 - (x - 128) * 3 / 4);
        return int256(1376 - (x - 256) / 2);
    }
}
