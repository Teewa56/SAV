// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IPoolManager} from "@uniswap/v4-core/interfaces/IPoolManager.sol";
import {IUnlockCallback} from "@uniswap/v4-core/interfaces/callback/IUnlockCallback.sol";
import {IERC20Minimal} from "@uniswap/v4-core/interfaces/external/IERC20Minimal.sol";
import {PoolKey} from "@uniswap/v4-core/types/PoolKey.sol";
import {Currency, CurrencyLibrary} from "@uniswap/v4-core/types/Currency.sol";
import {BalanceDelta, BalanceDeltaLibrary} from "@uniswap/v4-core/types/BalanceDelta.sol";
import {SwapParams} from "@uniswap/v4-core/types/PoolOperation.sol";

interface IHookInputCollector {
    function collectInput() external returns (Currency inputCurrency, uint256 amount);
}

/// @notice Minimal single-swap v4 router for CertifiedCurveHook.
/// @dev Settles the trader's input before asking the hook to collect its input
///      delta, avoiding reliance on unrelated tokens held by PoolManager.
contract SAVSwapRouter is IUnlockCallback {
    using CurrencyLibrary for Currency;
    using BalanceDeltaLibrary for BalanceDelta;

    error NotPoolManager();
    error ReentrantCall();
    error InvalidDelta();
    error LimitNotMet();
    error NativeValueMismatch();
    error TokenTransferFailed();
    error HookInputMismatch();

    struct Request {
        PoolKey key;
        SwapParams params;
        bytes hookData;
        address payer;
        address recipient;
        uint256 amountLimit;
        uint256 nativeValue;
    }

    IPoolManager public immutable poolManager;
    bool private active;

    constructor(IPoolManager manager) { poolManager = manager; }
    receive() external payable {}

    /// @param amountLimit Minimum output for exact-input; maximum input for exact-output.
    function swap(
        PoolKey calldata key,
        SwapParams calldata params,
        bytes calldata hookData,
        address recipient,
        uint256 amountLimit
    ) external payable returns (BalanceDelta delta) {
        if (active) revert ReentrantCall();
        active = true;
        Request memory request = Request(key, params, hookData, msg.sender, recipient, amountLimit, msg.value);
        bytes memory result = poolManager.unlock(abi.encode(request));
        uint256 refund;
        (delta, refund) = abi.decode(result, (BalanceDelta, uint256));
        active = false;
        if (refund != 0) Currency.wrap(address(0)).transfer(msg.sender, refund);
    }

    function unlockCallback(bytes calldata data) external returns (bytes memory) {
        if (msg.sender != address(poolManager)) revert NotPoolManager();
        Request memory request = abi.decode(data, (Request));
        BalanceDelta delta = poolManager.swap(request.key, request.params, request.hookData);
        int128 amount0 = delta.amount0();
        int128 amount1 = delta.amount1();
        Currency inputCurrency;
        Currency outputCurrency;
        uint256 inputAmount;
        uint256 outputAmount;
        if (amount0 < 0 && amount1 > 0) {
            inputCurrency = request.key.currency0;
            outputCurrency = request.key.currency1;
            inputAmount = uint256(-int256(amount0));
            outputAmount = uint256(uint128(amount1));
        } else if (amount1 < 0 && amount0 > 0) {
            inputCurrency = request.key.currency1;
            outputCurrency = request.key.currency0;
            inputAmount = uint256(-int256(amount1));
            outputAmount = uint256(uint128(amount0));
        } else {
            revert InvalidDelta();
        }

        if (request.params.amountSpecified < 0) {
            if (outputAmount < request.amountLimit) revert LimitNotMet();
        } else if (inputAmount > request.amountLimit) {
            revert LimitNotMet();
        }

        _settleInput(inputCurrency, request.payer, inputAmount, request.nativeValue);
        (Currency collectedCurrency, uint256 collectedAmount) = IHookInputCollector(address(request.key.hooks)).collectInput();
        if (!(collectedCurrency == inputCurrency) || collectedAmount != inputAmount) revert HookInputMismatch();
        poolManager.take(outputCurrency, request.recipient, outputAmount);
        uint256 refund = inputCurrency.isAddressZero()
            ? request.nativeValue - inputAmount
            : request.nativeValue;
        return abi.encode(delta, refund);
    }

    function _settleInput(Currency currency, address payer, uint256 amount, uint256 nativeValue) private {
        if (currency.isAddressZero()) {
            if (nativeValue < amount) revert NativeValueMismatch();
            poolManager.settle{value: amount}();
        } else {
            if (nativeValue != 0) revert NativeValueMismatch();
            poolManager.sync(currency);
            bool ok = IERC20Minimal(Currency.unwrap(currency)).transferFrom(payer, address(poolManager), amount);
            if (!ok) revert TokenTransferFailed();
            poolManager.settleFor(address(this));
        }
    }
}
