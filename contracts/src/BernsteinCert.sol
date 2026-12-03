// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// @notice Shape checker and directed-rounded evaluator for SAV Bernstein curves.
/// @dev Slope bounds are magnitudes m and M, each encoded as an exact fraction.
library BernsteinCert {
    error InvalidEvaluationInput();
    error UnsafeEvaluationRange();

    struct Piece {
        uint256 left;
        uint256 right;
        int256[] controls;
    }

    struct SlopeBounds {
        uint256 mNumerator;
        uint256 mDenominator;
        uint256 maxNumerator;
        uint256 maxDenominator;
        bool requireConvex;
    }

    /// @notice Check strict decrease, exact slope bounds, and optional convexity.
    function validPiece(Piece memory piece, SlopeBounds memory bounds)
        internal
        pure
        returns (bool)
    {
        if (piece.right <= piece.left) return false;
        uint256 width = piece.right - piece.left;
        if ((width & (width - 1)) != 0) return false;

        uint256 count = piece.controls.length;
        if (count < 2) return false;
        if (
            bounds.mNumerator == 0 || bounds.mDenominator == 0
                || bounds.maxDenominator == 0
        ) return false;
        if (!_productGe(
            bounds.maxNumerator,
            bounds.mDenominator,
            bounds.mNumerator,
            bounds.maxDenominator
        )) return false;

        uint256 degree = count - 1;
        uint256 previousDrop = 0;
        for (uint256 i; i < degree; ++i) {
            int256 high = piece.controls[i];
            int256 low = piece.controls[i + 1];
            if (high <= low) return false;
            (bool fits, uint256 drop) = _positiveDifference(high, low);
            if (!fits) return false;

            if (i != 0 && bounds.requireConvex && previousDrop < drop) {
                // Convexity is c[i+1] - 2*c[i] + c[i-1] >= 0,
                // equivalently successive positive drops are non-increasing.
                return false;
            }

            if (degree > type(uint256).max / drop) return false;
            uint256 scaledDrop = degree * drop;
            if (!_productGe(scaledDrop, bounds.mDenominator, bounds.mNumerator, width)) {
                return false;
            }
            if (!_productGe(bounds.maxNumerator, width, scaledDrop, bounds.maxDenominator)) {
                return false;
            }
            previousDrop = drop;
        }
        return true;
    }

    /// @notice Check all pieces and exact contiguous C0 joints.
    function validCurve(Piece[] memory pieces, SlopeBounds memory bounds)
        internal
        pure
        returns (bool)
    {
        if (pieces.length == 0) return false;
        for (uint256 i; i < pieces.length; ++i) {
            if (!validPiece(pieces[i], bounds)) return false;
            if (i != 0) {
                Piece memory previous = pieces[i - 1];
                Piece memory current = pieces[i];
                if (previous.right != current.left) return false;
                if (previous.controls[previous.controls.length - 1] != current.controls[0]) {
                    return false;
                }
            }
        }
        return true;
    }

    /// @notice Evaluate controls at an integer offset using SAV's ceil-rounded recurrence.
    /// @dev Requires non-increasing controls. The explicit bit budget enforces the
    ///      int256 bound p + k + bits(max |c_i|) + 1 <= 255.
    function evaluate(
        int256[] memory controls,
        uint256 offset,
        uint256 width,
        uint16 parameterBits,
        uint16 guardBits
    ) internal pure returns (int256) {
        if (
            controls.length == 0 || width == 0 || (width & (width - 1)) != 0
                || offset > width
        ) revert InvalidEvaluationInput();

        uint256 widthBits = _log2(width);
        if (
            parameterBits < widthBits || parameterBits > 254 || guardBits > 254
        ) revert InvalidEvaluationInput();

        uint256 maxCoefficientBits = 0;
        for (uint256 i; i < controls.length; ++i) {
            uint256 bits = _bitLength(_abs(controls[i]));
            if (bits > maxCoefficientBits) maxCoefficientBits = bits;
            if (i != 0 && controls[i - 1] < controls[i]) {
                revert InvalidEvaluationInput();
            }
        }
        if (uint256(parameterBits) + uint256(guardBits) + maxCoefficientBits + 1 > 255) {
            revert UnsafeEvaluationRange();
        }

        uint256 denominatorU = uint256(1) << parameterBits;
        uint256 parameter = offset << (parameterBits - widthBits);
        // Safe because parameterBits is bounded above by 254.
        // forge-lint: disable-next-line(unsafe-typecast)
        int256 denominator = int256(denominatorU);
        int256 guardScale = int256(uint256(1) << guardBits);

        int256[] memory work = new int256[](controls.length);
        for (uint256 i; i < controls.length; ++i) {
            work[i] = controls[i] * guardScale;
        }

        // parameter <= 2^parameterBits <= 2^254.
        // forge-lint: disable-next-line(unsafe-typecast)
        int256 signedParameter = int256(parameter);
        uint256 active = work.length;
        while (active > 1) {
            for (uint256 i; i + 1 < active; ++i) {
                int256 delta = work[i + 1] - work[i]; // non-positive by the order check
                int256 product = signedParameter * delta;
                // Solidity signed division truncates toward zero, which is ceil
                // for this non-positive product.
                work[i] = work[i] + product / denominator;
            }
            --active;
        }

        int256 finalDenominator = int256(uint256(1) << guardBits);
        return _ceilDivSigned(work[0], finalDenominator);
    }

    function _positiveDifference(int256 high, int256 low)
        private
        pure
        returns (bool fits, uint256 difference)
    {
        if (low < 0 && high > type(int256).max + low) return (false, 0);
        // The checked difference is positive and at most int256.max.
        // forge-lint: disable-next-line(unsafe-typecast)
        return (true, uint256(high - low));
    }

    function _productGe(uint256 a, uint256 b, uint256 c, uint256 d)
        internal
        pure
        returns (bool)
    {
        uint256 aHi;
        uint256 aLo;
        uint256 cHi;
        uint256 cLo;
        assembly ("memory-safe") {
            let mmA := mulmod(a, b, not(0))
            aLo := mul(a, b)
            aHi := sub(sub(mmA, aLo), lt(mmA, aLo))
            let mmC := mulmod(c, d, not(0))
            cLo := mul(c, d)
            cHi := sub(sub(mmC, cLo), lt(mmC, cLo))
        }
        return aHi > cHi || (aHi == cHi && aLo >= cLo);
    }

    function _abs(int256 value) private pure returns (uint256) {
        if (value >= 0) {
            // Nonnegative int256 values fit in uint256 without truncation.
            // forge-lint: disable-next-line(unsafe-typecast)
            return uint256(value);
        }
        // value + 1 is representable even for int256.min; negation is safe.
        // forge-lint: disable-next-line(unsafe-typecast)
        return uint256(-(value + 1)) + 1;
    }

    function _bitLength(uint256 value) private pure returns (uint256 bits) {
        while (value != 0) {
            ++bits;
            value >>= 1;
        }
    }

    function _log2(uint256 value) private pure returns (uint256 bits) {
        while (value > 1) {
            ++bits;
            value >>= 1;
        }
    }

    function _ceilDivSigned(int256 numerator, int256 denominator)
        private
        pure
        returns (int256 quotient)
    {
        quotient = numerator / denominator;
        if (numerator > 0 && numerator % denominator != 0) ++quotient;
    }
}
