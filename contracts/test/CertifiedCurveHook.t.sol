// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "../../lib/v4-core/lib/openzeppelin-contracts/lib/forge-std/src/Test.sol";
import {PoolManager} from "@uniswap/v4-core/PoolManager.sol";
import {IHooks} from "@uniswap/v4-core/interfaces/IHooks.sol";
import {PoolKey} from "@uniswap/v4-core/types/PoolKey.sol";
import {Currency} from "@uniswap/v4-core/types/Currency.sol";
import {BalanceDelta, BalanceDeltaLibrary} from "@uniswap/v4-core/types/BalanceDelta.sol";
import {SwapParams} from "@uniswap/v4-core/types/PoolOperation.sol";
import {BernsteinCert} from "../src/BernsteinCert.sol";
import {CertifiedCurveHook} from "../src/CertifiedCurveHook.sol";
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
}
