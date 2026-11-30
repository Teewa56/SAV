// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {BernsteinCert} from "../src/BernsteinCert.sol";

contract BernsteinGasHarness {
    function evaluate(int256[] calldata controls, uint256 offset, uint256 width, uint16 p, uint16 k)
        external
        pure
        returns (int256)
    {
        int256[] memory copy = controls;
        return BernsteinCert.evaluate(copy, offset, width, p, k);
    }

    function validate(BernsteinCert.Piece[] calldata pieces, BernsteinCert.SlopeBounds calldata bounds)
        external
        pure
        returns (bool)
    {
        BernsteinCert.Piece[] memory copy = pieces;
        BernsteinCert.SlopeBounds memory copyBounds = bounds;
        return BernsteinCert.validCurve(copy, copyBounds);
    }

    function evaluatePiecewise(
        BernsteinCert.Piece[] calldata pieces,
        uint256 x,
        uint16 p,
        uint16 k
    ) external pure returns (int256) {
        for (uint256 i; i < pieces.length; ++i) {
            BernsteinCert.Piece calldata piece = pieces[i];
            if (x >= piece.left && x <= piece.right) {
                int256[] memory controls = piece.controls;
                return BernsteinCert.evaluate(controls, x - piece.left, piece.right - piece.left, p, k);
            }
        }
        revert("outside benchmark domain");
    }
}

/// @notice Reproducible microbenchmarks. Run with `forge test --match-contract BernsteinGasBenchmark -vvvv`.
contract BernsteinGasBenchmark {
    event GasSample(string operation, uint256 degree, uint256 pieces, uint256 guardBits, uint256 gasUsed);

    BernsteinGasHarness private harness;

    function setUp() public { harness = new BernsteinGasHarness(); }

    function testGasEvaluatorDegreeAndGuardBits() public {
        uint256[5] memory degrees = [uint256(1), 2, 4, 8, 16];
        uint16[6] memory guards = [uint16(0), 2, 4, 8, 12, 16];
        for (uint256 i; i < degrees.length; ++i) {
            int256[] memory controls = _linearControls(degrees[i]);
            for (uint256 j; j < guards.length; ++j) {
                uint256 beforeGas = gasleft();
                int256 value = harness.evaluate(controls, 257, 512, 9, guards[j]);
                uint256 used = beforeGas - gasleft();
                require(value > 0, "invalid evaluator result");
                emit GasSample("evaluate", degrees[i], 1, guards[j], used);
            }
        }
    }

    function testGasCheckerDegreeAndPieceCount() public {
        uint256[4] memory degrees = [uint256(1), 2, 4, 8];
        uint256[4] memory counts = [uint256(1), 2, 4, 8];
        BernsteinCert.SlopeBounds memory bounds = _bounds();
        for (uint256 i; i < degrees.length; ++i) {
            for (uint256 j; j < counts.length; ++j) {
                BernsteinCert.Piece[] memory pieces = _linearPieces(degrees[i], counts[j]);
                uint256 beforeGas = gasleft();
                bool valid = harness.validate(pieces, bounds);
                uint256 used = beforeGas - gasleft();
                require(valid, "benchmark certificate invalid");
                emit GasSample("validate", degrees[i], counts[j], 0, used);
            }
        }
    }

    function testGasPiecewiseLookupAndGuardBits() public {
        uint256[5] memory counts = [uint256(1), 2, 4, 8, 16];
        uint16[4] memory guards = [uint16(0), 4, 8, 16];
        for (uint256 i; i < counts.length; ++i) {
            BernsteinCert.Piece[] memory pieces = _linearPieces(2, counts[i]);
            for (uint256 j; j < guards.length; ++j) {
                uint256 beforeGas = gasleft();
                int256 value = harness.evaluatePiecewise(pieces, 511, 9, guards[j]);
                uint256 used = beforeGas - gasleft();
                require(value > 0, "invalid piecewise evaluation");
                emit GasSample("piecewise-evaluate", 2, counts[i], guards[j], used);
            }
        }
    }

    function _linearControls(uint256 degree) private pure returns (int256[] memory controls) {
        controls = new int256[](degree + 1);
        uint256 drop = 4000 / degree;
        for (uint256 i; i <= degree; ++i) {
            controls[i] = int256(10_000 - i * drop);
        }
    }

    function _linearPieces(uint256 degree, uint256 count)
        private
        pure
        returns (BernsteinCert.Piece[] memory pieces)
    {
        pieces = new BernsteinCert.Piece[](count);
        uint256 width = 512 / count;
        uint256 pieceDrop = 4000 / count;
        for (uint256 i; i < count; ++i) {
            int256[] memory controls = new int256[](degree + 1);
            uint256 start = 10_000 - i * pieceDrop;
            for (uint256 j; j <= degree; ++j) {
                uint256 baseDrop = pieceDrop / degree;
                uint256 remainder = pieceDrop % degree;
                uint256 extraDrop = j < remainder ? j : remainder;
                controls[j] = int256(start - j * baseDrop - extraDrop);
            }
            pieces[i] = BernsteinCert.Piece(i * width, (i + 1) * width, controls);
        }
    }

    function _bounds() private pure returns (BernsteinCert.SlopeBounds memory) {
        return BernsteinCert.SlopeBounds({
            mNumerator: 15,
            mDenominator: 2,
            maxNumerator: 8,
            maxDenominator: 1,
            requireConvex: true
        });
    }
}
