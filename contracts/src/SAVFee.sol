// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// @notice Integer proportional input-fee arithmetic used by SAV.
/// @dev Fees are rounded down and retained by the pool. net(gross) is therefore
///      ceil((denominator - numerator) * gross / denominator).
library SAVFee {
    error InvalidRate();
    error MulDivOverflow();

    /// @notice Fee in integer token units: floor(numerator * gross / denominator).
    function fee(uint256 gross, uint256 numerator, uint256 denominator)
        internal
        pure
        returns (uint256)
    {
        _checkRate(numerator, denominator);
        return _mulDiv(gross, numerator, denominator);
    }

    /// @notice Effective input after the fee is retained by the pool.
    function net(uint256 gross, uint256 numerator, uint256 denominator)
        internal
        pure
        returns (uint256)
    {
        return gross - fee(gross, numerator, denominator);
    }

    /// @notice Least gross amount whose effective input equals targetNet.
    /// @dev For C = denominator - numerator, net(q) = ceil(C*q/denominator).
    ///      Thus the least q for targetNet > 0 is
    ///      floor((targetNet - 1)*denominator/C) + 1.
    function grossForNet(uint256 targetNet, uint256 numerator, uint256 denominator)
        internal
        pure
        returns (uint256)
    {
        _checkRate(numerator, denominator);
        if (targetNet == 0) return 0;
        return _mulDiv(targetNet - 1, denominator, denominator - numerator) + 1;
    }

    function _checkRate(uint256 numerator, uint256 denominator) private pure {
        if (denominator == 0 || numerator >= denominator) revert InvalidRate();
    }

    /// @dev Full-precision floor(x * y / denominator), adapted from the
    ///      standard 512-bit mulDiv construction. Reverts only if the result
    ///      cannot fit in uint256 or denominator is zero.
    function _mulDiv(uint256 x, uint256 y, uint256 denominator)
        private
        pure
        returns (uint256 result)
    {
        unchecked {
            uint256 prod0;
            uint256 prod1;
            assembly ("memory-safe") {
                let mm := mulmod(x, y, not(0))
                prod0 := mul(x, y)
                prod1 := sub(sub(mm, prod0), lt(mm, prod0))
            }

            if (prod1 == 0) return prod0 / denominator;
            if (denominator <= prod1) revert MulDivOverflow();

            uint256 remainder;
            assembly ("memory-safe") {
                remainder := mulmod(x, y, denominator)
                prod1 := sub(prod1, gt(remainder, prod0))
                prod0 := sub(prod0, remainder)
            }

            uint256 twos = denominator & (0 - denominator);
            assembly ("memory-safe") {
                denominator := div(denominator, twos)
                prod0 := div(prod0, twos)
                twos := add(div(sub(0, twos), twos), 1)
            }
            prod0 |= prod1 * twos;

            // Newton-Raphson inverse modulo 2^256; six rounds reach 256 bits.
            uint256 inverse = (3 * denominator) ^ 2;
            inverse *= 2 - denominator * inverse;
            inverse *= 2 - denominator * inverse;
            inverse *= 2 - denominator * inverse;
            inverse *= 2 - denominator * inverse;
            inverse *= 2 - denominator * inverse;
            inverse *= 2 - denominator * inverse;
            result = prod0 * inverse;
        }
    }
}
