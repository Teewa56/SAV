// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {BernsteinCert} from "../src/BernsteinCert.sol";

interface VmJson {
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonUint(string calldata json, string calldata key)
        external
        pure
        returns (uint256);
    function parseJsonIntArray(string calldata json, string calldata key)
        external
        pure
        returns (int256[] memory);
    function parseJsonUintArray(string calldata json, string calldata key)
        external
        pure
        returns (uint256[] memory);
    function parseJsonBool(string calldata json, string calldata key)
        external
        pure
        returns (bool);
    function toString(uint256 value) external pure returns (string memory);
}

contract BernsteinCertTest {
    VmJson private constant vm =
        VmJson(address(uint160(uint256(keccak256("hevm cheat code")))));

    function testQuadraticCertificateChecksExactSlopeAndConvexity() external pure {
        int256[] memory controls = new int256[](3);
        controls[0] = 10_000;
        controls[1] = 9_000;
        controls[2] = 8_500;
        BernsteinCert.Piece memory piece = BernsteinCert.Piece(0, 128, controls);
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 125,
            mDenominator: 16,
            maxNumerator: 125,
            maxDenominator: 8,
            requireConvex: true
        });
        require(BernsteinCert.validPiece(piece, bounds), "valid certificate rejected");

        bounds.mNumerator = 126;
        require(!BernsteinCert.validPiece(piece, bounds), "too-strong min slope accepted");
        bounds.mNumerator = 125;
        bounds.requireConvex = false;
        bounds.maxNumerator = 124;
        require(!BernsteinCert.validPiece(piece, bounds), "too-small max slope accepted");
    }

    function testConvexityFlagAndPiecewiseC0() external pure {
        int256[] memory first = new int256[](3);
        first[0] = 100;
        first[1] = 98;
        first[2] = 95; // drops 2, 3: decreasing, concave
        BernsteinCert.Piece memory concave = BernsteinCert.Piece(0, 8, first);
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 1,
            mDenominator: 2,
            maxNumerator: 3,
            maxDenominator: 4,
            requireConvex: true
        });
        require(!BernsteinCert.validPiece(concave, bounds), "concave piece accepted as convex");
        bounds.requireConvex = false;
        require(BernsteinCert.validPiece(concave, bounds), "convexity opt-out rejected");

        int256[] memory leftControls = new int256[](3);
        leftControls[0] = 10_000;
        leftControls[1] = 9_000;
        leftControls[2] = 8_500;
        int256[] memory rightControls = new int256[](3);
        rightControls[0] = 8_500;
        rightControls[1] = 8_100;
        rightControls[2] = 7_800;
        BernsteinCert.Piece[] memory pieces = new BernsteinCert.Piece[](2);
        pieces[0] = BernsteinCert.Piece(0, 128, leftControls);
        pieces[1] = BernsteinCert.Piece(128, 256, rightControls);
        bounds.mNumerator = 4;
        bounds.mDenominator = 1;
        bounds.maxNumerator = 16;
        bounds.maxDenominator = 1;
        bounds.requireConvex = true;
        require(BernsteinCert.validCurve(pieces, bounds), "valid C0 curve rejected");

        pieces[1] = BernsteinCert.Piece(129, 257, rightControls);
        require(!BernsteinCert.validCurve(pieces, bounds), "domain gap accepted");
        pieces[1] = BernsteinCert.Piece(128, 256, rightControls);
        rightControls[0] = 8_501;
        pieces[1] = BernsteinCert.Piece(128, 256, rightControls);
        require(!BernsteinCert.validCurve(pieces, bounds), "unequal joint accepted");
    }

    function testRejectsInvalidDomainsAndControls() external pure {
        int256[] memory controls = new int256[](2);
        controls[0] = 5;
        controls[1] = 4;
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 1,
            mDenominator: 100,
            maxNumerator: 1,
            maxDenominator: 1,
            requireConvex: false
        });
        require(
            !BernsteinCert.validPiece(BernsteinCert.Piece(0, 12, controls), bounds),
            "non-power-of-two width accepted"
        );
        require(
            !BernsteinCert.validPiece(BernsteinCert.Piece(0, 8, new int256[](1)), bounds),
            "degree-zero piece accepted"
        );
        controls[1] = 5;
        require(
            !BernsteinCert.validPiece(BernsteinCert.Piece(0, 8, controls), bounds),
            "non-strict decrease accepted"
        );
    }

    function testFuzzRandomPiecewiseCertificatesAndMonotonicity(
        uint256 rawDropLeft,
        uint256 rawDropRight,
        uint256 rawOffsetA,
        uint256 rawOffsetB
    ) external pure {
        uint256 dropLeft = rawDropLeft % 15 + 2;
        uint256 dropRight = rawDropRight % 15 + 2;
        uint256 offsetA = rawOffsetA % 17;
        uint256 offsetB = rawOffsetB % 17;
        if (offsetA > offsetB) (offsetA, offsetB) = (offsetB, offsetA);

        int256 joint = 1000 - int256(dropLeft);
        int256[] memory leftControls = new int256[](2);
        leftControls[0] = 1000;
        leftControls[1] = joint;
        int256[] memory rightControls = new int256[](2);
        rightControls[0] = joint;
        rightControls[1] = joint - int256(dropRight);
        BernsteinCert.Piece[] memory pieces = new BernsteinCert.Piece[](2);
        pieces[0] = BernsteinCert.Piece(0, 8, leftControls);
        pieces[1] = BernsteinCert.Piece(8, 16, rightControls);
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
            mNumerator: 1,
            mDenominator: 4,
            maxNumerator: 2,
            maxDenominator: 1,
            requireConvex: false
        });

        require(BernsteinCert.validCurve(pieces, bounds), "valid randomized curve rejected");
        int256 a = _evaluatePiecewise(pieces, offsetA);
        int256 b = _evaluatePiecewise(pieces, offsetB);
        require(a >= b, "piecewise evaluator increased");

        rightControls[0] += 1;
        pieces[1] = BernsteinCert.Piece(8, 16, rightControls);
        require(!BernsteinCert.validCurve(pieces, bounds), "randomized unequal joint accepted");
    }

    function _evaluatePiecewise(BernsteinCert.Piece[] memory pieces, uint256 x)
        private
        pure
        returns (int256)
    {
        uint256 pieceIndex = x <= pieces[0].right ? 0 : 1;
        BernsteinCert.Piece memory piece = pieces[pieceIndex];
        return BernsteinCert.evaluate(piece.controls, x - piece.left, piece.right - piece.left, 4, 2);
    }

    function testPythonDifferentialVectors() external view {
        string memory json = vm.readFile("contracts/test/bernstein_vectors.json");
        uint256 caseCount = vm.parseJsonUint(json, ".case_count");
        uint256 checked;
        for (uint256 i; i < caseCount; ++i) {
            string memory base = string.concat(".cases[", vm.toString(i), "]");
            int256[] memory controls = vm.parseJsonIntArray(
                json, string.concat(base, ".controls")
            );
            uint256[] memory offsets = vm.parseJsonUintArray(
                json, string.concat(base, ".offsets")
            );
            int256[] memory expected = vm.parseJsonIntArray(
                json, string.concat(base, ".expected")
            );
            uint256 width = vm.parseJsonUint(json, string.concat(base, ".width"));
            uint16 p = uint16(vm.parseJsonUint(json, string.concat(base, ".parameter_bits")));
            uint16 k = uint16(vm.parseJsonUint(json, string.concat(base, ".guard_bits")));
            require(offsets.length == expected.length, "bad vector lengths");
            for (uint256 j; j < offsets.length; ++j) {
                int256 actual = BernsteinCert.evaluate(controls, offsets[j], width, p, k);
                require(actual == expected[j], "Solidity/Python evaluator mismatch");
                ++checked;
            }
        }
        require(checked >= 1000, "too few differential vectors");
    }

    function testPythonCertificateCheckerVectors() external view {
        string memory json = vm.readFile("contracts/test/bernstein_vectors.json");
        uint256 caseCount = vm.parseJsonUint(json, ".checker_case_count");
        for (uint256 i; i < caseCount; ++i) {
            string memory base = string.concat(".checker_cases[", vm.toString(i), "]");
            uint256[] memory domain = vm.parseJsonUintArray(json, string.concat(base, ".domain"));
            int256[] memory controls = vm.parseJsonIntArray(
                json, string.concat(base, ".controls")
            );
            BernsteinCert.Piece memory piece = BernsteinCert.Piece(
                domain[0], domain[1], controls
            );
            BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds({
                mNumerator: vm.parseJsonUint(json, string.concat(base, ".m_numerator")),
                mDenominator: vm.parseJsonUint(json, string.concat(base, ".m_denominator")),
                maxNumerator: vm.parseJsonUint(json, string.concat(base, ".max_numerator")),
                maxDenominator: vm.parseJsonUint(json, string.concat(base, ".max_denominator")),
                requireConvex: vm.parseJsonBool(json, string.concat(base, ".require_convex"))
            });
            bool expected = vm.parseJsonUint(json, string.concat(base, ".valid")) == 1;
            require(
                BernsteinCert.validPiece(piece, bounds) == expected,
                string.concat("checker/Python mismatch index=", vm.toString(i))
            );
        }
        require(caseCount >= 4, "too few checker vectors");
    }

    function testFuzzProductGeMatchesIndependent512BitReference(
        uint256 a,
        uint256 b,
        uint256 c,
        uint256 d
    ) external pure {
        bool actual = BernsteinCert._productGe(a, b, c, d);
        (uint256 aHi, uint256 aLo) = _referenceProduct(a, b);
        (uint256 cHi, uint256 cLo) = _referenceProduct(c, d);
        bool expected = aHi > cHi || (aHi == cHi && aLo >= cLo);
        require(actual == expected, "512-bit product comparison mismatch");
    }

    function testProductGeAtUint256Boundaries() external pure {
        uint256 max = type(uint256).max;
        require(BernsteinCert._productGe(max, max, max, max), "equal max products");
        require(
            BernsteinCert._productGe(max, max, max, max - 1),
            "max product must exceed adjacent product"
        );
        require(
            !BernsteinCert._productGe(max, max - 1, max, max),
            "adjacent product must not exceed max product"
        );
        require(BernsteinCert._productGe(0, max, 0, 0), "zero products are equal");
        require(!BernsteinCert._productGe(0, 0, 1, 1), "zero below positive product");
    }

    function checkProductGeAllUint256(uint256 a, uint256 b, uint256 c, uint256 d)
        external
        pure
    {
        assert(
            BernsteinCert._productGe(a, b, c, d)
                == _referenceProductGe(a, b, c, d)
        );
    }

    function checkLinearValidPieceMatchesReference(
        uint256 left,
        uint256 right,
        int256 high,
        int256 low,
        uint256 mNumerator,
        uint256 mDenominator,
        uint256 maxNumerator,
        uint256 maxDenominator,
        bool requireConvex
    ) external pure {
        int256[] memory controls = new int256[](2);
        controls[0] = high;
        controls[1] = low;
        BernsteinCert.Piece memory piece = BernsteinCert.Piece(left, right, controls);
        BernsteinCert.SlopeBounds memory bounds = BernsteinCert.SlopeBounds(
            mNumerator,
            mDenominator,
            maxNumerator,
            maxDenominator,
            requireConvex
        );
        assert(
            BernsteinCert.validPiece(piece, bounds)
                == _referenceLinearValidPiece(
                    left,
                    right,
                    high,
                    low,
                    mNumerator,
                    mDenominator,
                    maxNumerator,
                    maxDenominator
                )
        );
    }

    function _referenceLinearValidPiece(
        uint256 left,
        uint256 right,
        int256 high,
        int256 low,
        uint256 mNumerator,
        uint256 mDenominator,
        uint256 maxNumerator,
        uint256 maxDenominator
    ) private pure returns (bool) {
        if (right <= left) return false;
        uint256 width = right - left;
        if ((width & (width - 1)) != 0) return false;
        if (
            mNumerator == 0 || mDenominator == 0 || maxDenominator == 0
                || !_referenceProductGe(maxNumerator, mDenominator, mNumerator, maxDenominator)
        ) return false;
        if (high <= low) return false;
        if (low < 0 && high > type(int256).max + low) return false;
        uint256 drop = uint256(high - low);
        return _referenceProductGe(drop, mDenominator, mNumerator, width)
            && _referenceProductGe(maxNumerator, width, drop, maxDenominator);
    }

    function _referenceProductGe(uint256 a, uint256 b, uint256 c, uint256 d)
        private
        pure
        returns (bool)
    {
        (uint256 aHi, uint256 aLo) = _referenceProduct(a, b);
        (uint256 cHi, uint256 cLo) = _referenceProduct(c, d);
        return aHi > cHi || (aHi == cHi && aLo >= cLo);
    }

    function _referenceProduct(uint256 a, uint256 b)
        private
        pure
        returns (uint256 high, uint256 low)
    {
        uint256 mask = type(uint128).max;
        uint256 aLow = a & mask;
        uint256 aHigh = a >> 128;
        uint256 bLow = b & mask;
        uint256 bHigh = b >> 128;

        uint256 lowLow = aLow * bLow;
        uint256 lowHigh = aLow * bHigh;
        uint256 highLow = aHigh * bLow;
        uint256 highHigh = aHigh * bHigh;
        uint256 middle = (lowLow >> 128) + (lowHigh & mask) + (highLow & mask);

        low = ((middle & mask) << 128) | (lowLow & mask);
        high = highHigh + (lowHigh >> 128) + (highLow >> 128) + (middle >> 128);
    }
}
