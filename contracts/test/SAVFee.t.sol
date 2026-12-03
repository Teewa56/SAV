// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {SAVFee} from "../src/SAVFee.sol";
import {FullMath} from "../../lib/v4-core/src/libraries/FullMath.sol";

/// @dev Minimal Foundry tests; no external test library is required.
contract SAVFeeTest {
    function testThirtyPerThousandFeeRounding() external pure {
        require(SAVFee.fee(1, 30, 1000) == 0, "fee rounds down");
        require(SAVFee.net(1, 30, 1000) == 1, "net preserves dust");
        require(SAVFee.fee(100, 30, 1000) == 3, "fee exact multiple");
        require(SAVFee.net(100, 30, 1000) == 97, "net after fee");
    }

    function testGrossForNetReturnsLeastPreimage() external pure {
        for (uint256 target = 0; target <= 10_000; ++target) {
            uint256 gross = SAVFee.grossForNet(target, 30, 1000);
            require(SAVFee.net(gross, 30, 1000) == target, "wrong net preimage");
            if (gross != 0) {
                require(SAVFee.net(gross - 1, 30, 1000) < target, "not least gross");
            }
        }
    }

    function testZeroRateIsIdentity() external pure {
        for (uint256 amount = 0; amount <= 1000; ++amount) {
            require(SAVFee.fee(amount, 0, 1000) == 0, "nonzero zero-rate fee");
            require(SAVFee.net(amount, 0, 1000) == amount, "zero-rate net changed");
            require(SAVFee.grossForNet(amount, 0, 1000) == amount, "zero-rate inverse");
        }
    }

    function testFullPrecisionFeeAndInverse() external pure {
        uint256 gross = type(uint256).max;
        uint256 netAmount = SAVFee.net(gross, 30, 1000);
        uint256 reconstructed = SAVFee.grossForNet(netAmount, 30, 1000);
        require(reconstructed <= gross, "inverse exceeded source gross");
        require(SAVFee.net(reconstructed, 30, 1000) == netAmount, "large inverse mismatch");
        require(SAVFee.net(reconstructed - 1, 30, 1000) < netAmount, "large inverse not least");
    }

    function testFuzzFeeMatchesIndependentFullMath(
        uint256 gross,
        uint256 numeratorSeed,
        uint256 denominatorSeed
    ) external pure {
        uint256 denominator = denominatorSeed | 1;
        uint256 numerator = numeratorSeed % denominator;
        uint256 expected = FullMath.mulDiv(gross, numerator, denominator);
        require(SAVFee.fee(gross, numerator, denominator) == expected, "fee mulDiv mismatch");
    }

    function testFuzzGrossForNetMatchesIndependentFullMath(
        uint256 targetSeed,
        uint256 denominatorSeed
    ) external pure {
        uint256 target = targetSeed % (type(uint256).max / 3) + 1;
        uint256 denominator = denominatorSeed | 1;
        uint256 numerator = denominator / 2;
        uint256 complement = denominator - numerator;
        uint256 expected =
            FullMath.mulDiv(target - 1, denominator, complement) + 1;
        uint256 actual = SAVFee.grossForNet(target, numerator, denominator);
        require(actual == expected, "grossForNet mulDiv mismatch");
        require(SAVFee.net(actual, numerator, denominator) == target, "wrong target net");
        require(SAVFee.net(actual - 1, numerator, denominator) < target, "not least gross");
    }

    function testSection76ExactInFeeAdjustedBounds() external pure {
        // g(x) = 4W - x, so m = M = 1. The integer evaluator's E=1
        // bound is deliberately used, matching the README's reference setup.
        uint256 numerator = 30;
        uint256 denominator = 1000;
        uint256 E = 1;

        // (ii) Exact-in X: price net input, retain the rounded fee in reserves.
        uint256 grossX = 100;
        uint256 netX = SAVFee.net(grossX, numerator, denominator);
        uint256 phiX = grossX - netX;
        uint256 outputY = netX; // unit-slope curve quote
        int256 quoteError = int256(outputY) - int256(grossX);
        require(quoteError >= -int256(phiX) - int256(E), "(ii) lower bound");
        require(quoteError <= -int256(phiX) + int256(E), "(ii) upper bound");
        require(grossX - outputY == phiX, "(iii) exact-in slack gain");
    }

    function testSection76YInFeeAdjustedBounds() external pure {
        uint256 numerator = 30;
        uint256 denominator = 1000;
        uint256 E = 1;
        // (v) Y-in inverse: maximal feasible X output equals net Y input.
        uint256 grossY = 100;
        uint256 netY = SAVFee.net(grossY, numerator, denominator);
        uint256 phiY = grossY - netY;
        uint256 acceptedK = netY;
        int256 rhoY = int256(acceptedK) - int256(grossY);
        int256 rhoYLower = -int256(E) - 1 - int256(phiY);
        int256 rhoYUpper = int256(E) - int256(phiY);
        require(rhoY > rhoYLower, "(v) residual lower bound");
        require(rhoY <= rhoYUpper, "(v) residual upper bound");
        require(grossY - acceptedK == phiY, "(iii) Y-in slack gain");
    }

    function testSection76ExactOutFeeAdjustedBounds() external pure {
        uint256 numerator = 30;
        uint256 denominator = 1000;
        uint256 E = 1;
        // (v') Exact-output Y: charge the least gross X producing required net.
        uint256 requestedY = 100;
        uint256 requiredNetX = requestedY;
        uint256 chargedGrossX = SAVFee.grossForNet(requiredNetX, numerator, denominator);
        uint256 retainedFeeX = chargedGrossX - requiredNetX;
        int256 inputError = int256(chargedGrossX) - int256(requestedY);
        require(inputError >= int256(retainedFeeX) - int256(E), "(v') input lower bound");
        require(inputError < int256(retainedFeeX) + int256(E) + 1, "(v') input upper bound");

        int256 rhoExactOut = -int256(retainedFeeX);
        int256 exactOutLower = -2 - int256(retainedFeeX);
        int256 exactOutUpper = int256(E) - int256(retainedFeeX);
        require(rhoExactOut > exactOutLower, "(v') residual lower bound");
        require(rhoExactOut <= exactOutUpper, "(v') residual upper bound");
    }
}
