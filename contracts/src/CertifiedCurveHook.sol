// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {BernsteinCert} from "./BernsteinCert.sol";
import {SAVFee} from "./SAVFee.sol";
import {IHooks} from "@uniswap/v4-core/interfaces/IHooks.sol";
import {IPoolManager} from "@uniswap/v4-core/interfaces/IPoolManager.sol";
import {PoolKey} from "@uniswap/v4-core/types/PoolKey.sol";
import {Currency, CurrencyLibrary} from "@uniswap/v4-core/types/Currency.sol";
import {BalanceDelta} from "@uniswap/v4-core/types/BalanceDelta.sol";
import {BeforeSwapDelta, toBeforeSwapDelta} from "@uniswap/v4-core/types/BeforeSwapDelta.sol";
import {ModifyLiquidityParams, SwapParams} from "@uniswap/v4-core/types/PoolOperation.sol";

/// @notice Single-pool SAV custom-curve hook. Deploy at an address whose low bits
/// are 0x2a88 (beforeInitialize, block add/remove liquidity, beforeSwap, delta).
/// @dev The hook holds its own reserves. Its swap delta cancels the native pool
/// swap; SAVSwapRouter settles user input, then collects the hook's input delta.
contract CertifiedCurveHook is IHooks {
    using CurrencyLibrary for Currency;

    error NotPoolManager();
    error WrongPool();
    error InvalidCertificate();
    error InvalidReserveState();
    error DomainViolation();
    error InvalidSwap();
    error DustTrade();
    error DeltaOverflow();
    error ReservesAlreadySeeded();
    error InsufficientSeed();
    error LiquidityDisabled();

    uint160 private constant REQUIRED_HOOK_BITS = 0x2a88;

    IPoolManager public immutable poolManager;
    address public immutable owner;
    Currency public immutable currency0;
    Currency public immutable currency1;
    uint256 public immutable feeNumerator;
    uint256 public immutable feeDenominator;
    uint16 public immutable parameterBits;
    uint16 public immutable guardBits;
    BernsteinCert.SlopeBounds private slopeBounds;
    BernsteinCert.Piece[] private curvePieces;

    uint256 public reserveX;
    uint256 public reserveY;
    bool public initialized;
    bool public seeded;
    bool private entered;
    address private pendingCollector;
    Currency private pendingInputCurrency;
    uint256 private pendingInputAmount;

    event ReservesSeeded(uint256 x, uint256 y);
    event CustomSwap(bool zeroForOne, bool exactInput, uint256 grossInput, uint256 output, uint256 x, uint256 y);

    receive() external payable {}

    constructor(
        IPoolManager manager,
        Currency token0,
        Currency token1,
        BernsteinCert.Piece[] memory pieces,
        BernsteinCert.SlopeBounds memory bounds,
        uint16 p,
        uint16 k,
        uint256 feeRateNumerator,
        uint256 feeRateDenominator
    ) {
        if ((uint160(address(this)) & ((1 << 14) - 1)) != REQUIRED_HOOK_BITS) revert InvalidCertificate();
        if (address(manager) == address(0) || token0 >= token1) revert InvalidCertificate();
        if (pieces.length == 0 || !BernsteinCert.validCurve(pieces, bounds)) revert InvalidCertificate();
        if (p > 254 || k > 254) revert InvalidCertificate();
        for (uint256 i; i < pieces.length; ++i) {
            if (p < _log2(pieces[i].right - pieces[i].left)) revert InvalidCertificate();
            if (pieces[i].controls[pieces[i].controls.length - 1] <= 0) revert InvalidCertificate();
        }
        // Validate the fee rate at construction.
        SAVFee.fee(0, feeRateNumerator, feeRateDenominator);
        poolManager = manager;
        owner = msg.sender;
        currency0 = token0;
        currency1 = token1;
        feeNumerator = feeRateNumerator;
        feeDenominator = feeRateDenominator;
        parameterBits = p;
        guardBits = k;
        slopeBounds = bounds;
        for (uint256 i; i < pieces.length; ++i) {
            BernsteinCert.Piece memory piece = pieces[i];
            curvePieces.push();
            BernsteinCert.Piece storage stored = curvePieces[curvePieces.length - 1];
            stored.left = piece.left;
            stored.right = piece.right;
            stored.controls = piece.controls;
        }
    }

    /// @notice Seed reserves after transferring both currencies to this hook.
    function seedReserves(uint256 x, uint256 y) external {
        if (msg.sender != owner || seeded) revert ReservesAlreadySeeded();
        if (x < curvePieces[0].left || x > curvePieces[curvePieces.length - 1].right) revert DomainViolation();
        if (_balance(currency0) < x || _balance(currency1) < y || y < _value(x)) {
            revert InsufficientSeed();
        }
        reserveX = x;
        reserveY = y;
        seeded = true;
        emit ReservesSeeded(x, y);
    }

    function beforeInitialize(address, PoolKey calldata key, uint160) external returns (bytes4) {
        _onlyManager();
        _checkKey(key);
        if (initialized) revert WrongPool();
        initialized = true;
        return IHooks.beforeInitialize.selector;
    }

    function beforeSwap(address sender, PoolKey calldata key, SwapParams calldata params, bytes calldata hookData)
        external
        returns (bytes4, BeforeSwapDelta, uint24)
    {
        _onlyManager();
        _checkKey(key);
        if (!initialized || !seeded || entered || pendingInputAmount != 0 || params.amountSpecified == 0) revert InvalidSwap();
        bool exactInput = params.amountSpecified < 0;
        uint256 specified = _abs(params.amountSpecified);
        uint256 grossInput;
        uint256 output;
        uint256 nextX = reserveX;
        uint256 nextY = reserveY;
        int128 unspecified;

        if (params.zeroForOne) {
            if (exactInput) {
                grossInput = specified;
                uint256 netInput = SAVFee.net(grossInput, feeNumerator, feeDenominator);
                nextX = reserveX + grossInput;
                if (nextX > _domainRight()) revert DomainViolation();
                output = _value(reserveX) - _value(reserveX + netInput);
                if (output == 0) revert DustTrade();
                if (output > reserveY) revert InvalidReserveState();
                nextY = reserveY - output;
            } else {
                output = specified;
                if (output >= reserveY) revert InvalidReserveState();
                uint256 startValue = _value(reserveX);
                if (output > startValue) revert InvalidSwap();
                uint256 netInput = _minimalNetForYOut(startValue - output);
                grossInput = SAVFee.grossForNet(netInput, feeNumerator, feeDenominator);
                nextX = reserveX + grossInput;
                if (nextX > _domainRight()) revert DomainViolation();
                if (_value(reserveX + netInput) > startValue - output) revert InvalidSwap();
                if (netInput != 0 && _value(reserveX + netInput - 1) <= startValue - output) {
                    revert InvalidSwap();
                }
                nextY = reserveY - output;
            }
        } else {
            if (exactInput) {
                grossInput = specified;
                uint256 netInput = SAVFee.net(grossInput, feeNumerator, feeDenominator);
                uint256 hintedK;
                if (hookData.length == 32) hintedK = abi.decode(hookData, (uint256));
                else if (hookData.length == 0) hintedK = _maxFeasibleXOut(netInput);
                else revert InvalidSwap();
                output = _checkMaxFeasibleXOut(hintedK, netInput);
                if (output == 0) revert DustTrade();
                nextX = reserveX - output;
                nextY = reserveY + grossInput;
            } else {
                output = specified; // token0/X out
                if (output == 0 || output > reserveX - _domainLeft()) revert DomainViolation();
                uint256 yRequired = _value(reserveX - output) - _value(reserveX);
                grossInput = SAVFee.grossForNet(yRequired, feeNumerator, feeDenominator);
                nextX = reserveX - output;
                nextY = reserveY + grossInput;
            }
        }

        if (nextY < _value(nextX)) revert InvalidReserveState();
        _fitDelta(grossInput);
        _fitDelta(output);

        // In exact-input mode the unspecified token is output. In exact-output
        // mode it is input; PoolManager uses the opposite delta convention.
        unspecified = exactInput ? _toInt128(-int256(output)) : _toInt128(int256(grossInput));

        reserveX = nextX;
        reserveY = nextY;
        entered = true;
        pendingCollector = sender;
        pendingInputCurrency = params.zeroForOne ? currency0 : currency1;
        pendingInputAmount = grossInput;

        // Output is settled from hook-held reserves. The router settles user
        // input after swap(), then calls collectInput() to take the hook credit.
        Currency outputCurrency = params.zeroForOne ? currency1 : currency0;
        if (outputCurrency.isAddressZero()) {
            poolManager.settle{value: output}();
        } else {
            poolManager.sync(outputCurrency);
            outputCurrency.transfer(address(poolManager), output);
            poolManager.settle();
        }
        entered = false;

        emit CustomSwap(params.zeroForOne, exactInput, grossInput, output, nextX, nextY);

        // Cancel the native concentrated-liquidity swap. Specified delta has
        // the opposite sign from amountSpecified and therefore preserves mode.
        int128 cancel = _toInt128(-params.amountSpecified);
        return (IHooks.beforeSwap.selector, toBeforeSwapDelta(cancel, unspecified), 0);
    }

    function afterSwap(address, PoolKey calldata key, SwapParams calldata params, BalanceDelta, bytes calldata)
        external
        returns (bytes4, int128)
    {
        _onlyManager();
        _checkKey(key);
        params;
        return (IHooks.afterSwap.selector, 0);
    }

    /// @notice Collects the hook's positive input delta after the caller settles input.
    function collectInput() external returns (Currency inputCurrency, uint256 amount) {
        if (msg.sender != pendingCollector || pendingInputAmount == 0) revert InvalidSwap();
        inputCurrency = pendingInputCurrency;
        amount = pendingInputAmount;
        pendingCollector = address(0);
        pendingInputAmount = 0;
        poolManager.take(inputCurrency, address(this), amount);
    }

    function beforeAddLiquidity(address, PoolKey calldata, ModifyLiquidityParams calldata, bytes calldata)
        external
        pure
        returns (bytes4)
    { revert LiquidityDisabled(); }

    function beforeRemoveLiquidity(address, PoolKey calldata, ModifyLiquidityParams calldata, bytes calldata)
        external
        pure
        returns (bytes4)
    { revert LiquidityDisabled(); }

    // Unused callbacks return their own selectors. Their address bits are not enabled.
    function afterInitialize(address, PoolKey calldata, uint160, int24) external pure returns (bytes4) { return IHooks.afterInitialize.selector; }
    function afterAddLiquidity(address, PoolKey calldata, ModifyLiquidityParams calldata, BalanceDelta, BalanceDelta, bytes calldata) external pure returns (bytes4, BalanceDelta) { return (IHooks.afterAddLiquidity.selector, BalanceDelta.wrap(0)); }
    function afterRemoveLiquidity(address, PoolKey calldata, ModifyLiquidityParams calldata, BalanceDelta, BalanceDelta, bytes calldata) external pure returns (bytes4, BalanceDelta) { return (IHooks.afterRemoveLiquidity.selector, BalanceDelta.wrap(0)); }
    function beforeDonate(address, PoolKey calldata, uint256, uint256, bytes calldata) external pure returns (bytes4) { return IHooks.beforeDonate.selector; }
    function afterDonate(address, PoolKey calldata, uint256, uint256, bytes calldata) external pure returns (bytes4) { return IHooks.afterDonate.selector; }

    function curveValue(uint256 x) external view returns (int256) { return _evaluate(x); }
    function pieceCount() external view returns (uint256) { return curvePieces.length; }
    function getPiece(uint256 index) external view returns (BernsteinCert.Piece memory) { return curvePieces[index]; }

    function _checkMaxFeasibleXOut(uint256 k, uint256 netY) private view returns (uint256) {
        uint256 maxK = reserveX - _domainLeft();
        if (k > maxK) revert DomainViolation();
        uint256 threshold = _value(reserveX) + netY;
        if (_value(reserveX - k) > threshold) revert InvalidSwap();
        if (k < maxK && _value(reserveX - k - 1) <= threshold) revert InvalidSwap();
        return k;
    }

    function _maxFeasibleXOut(uint256 netY) private view returns (uint256 lo) {
        uint256 hi = reserveX - _domainLeft();
        uint256 threshold = _value(reserveX) + netY;
        while (lo < hi) {
            uint256 distance = hi - lo;
            uint256 mid = lo + distance / 2 + distance % 2;
            if (_value(reserveX - mid) <= threshold) lo = mid;
            else hi = mid - 1;
        }
    }

    function _minimalNetForYOut(uint256 target) private view returns (uint256) {
        uint256 lo;
        uint256 hi = _domainRight() - reserveX;
        if (_value(reserveX + hi) > target) revert DomainViolation();
        while (lo < hi) {
            uint256 mid = lo + (hi - lo) / 2;
            if (_value(reserveX + mid) <= target) hi = mid;
            else lo = mid + 1;
        }
        return lo;
    }

    function _evaluate(uint256 x) private view returns (int256) {
        for (uint256 i; i < curvePieces.length; ++i) {
            BernsteinCert.Piece storage piece = curvePieces[i];
            if (x >= piece.left && x <= piece.right) {
                int256[] memory controls = piece.controls;
                return BernsteinCert.evaluate(controls, x - piece.left, piece.right - piece.left, parameterBits, guardBits);
            }
        }
        revert DomainViolation();
    }

    function _domainLeft() private view returns (uint256) { return curvePieces[0].left; }
    function _domainRight() private view returns (uint256) { return curvePieces[curvePieces.length - 1].right; }
    function _value(uint256 x) private view returns (uint256) {
        int256 result = _evaluate(x);
        if (result < 0) revert InvalidCertificate();
        return uint256(result);
    }
    function _checkKey(PoolKey calldata key) private view {
        if (!(key.currency0 == currency0) || !(key.currency1 == currency1) || address(key.hooks) != address(this) || key.fee != 0) revert WrongPool();
    }
    function _onlyManager() private view { if (msg.sender != address(poolManager)) revert NotPoolManager(); }
    function _balance(Currency c) private view returns (uint256) { return c.balanceOfSelf(); }
    function _abs(int256 x) private pure returns (uint256) {
        if (x == type(int256).min) revert InvalidSwap();
        return uint256(x < 0 ? -x : x);
    }
    function _toInt128(int256 x) private pure returns (int128) { if (x > type(int128).max || x < type(int128).min) revert DeltaOverflow(); return int128(x); }
    function _fitDelta(uint256 x) private pure { if (x > uint256(uint128(type(int128).max))) revert DeltaOverflow(); }
    function _log2(uint256 x) private pure returns (uint256 n) { while (x > 1) { ++n; x >>= 1; } }
}
