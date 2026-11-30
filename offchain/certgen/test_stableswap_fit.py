"""Check the reduced two-coin StableSwap equation used by the fitter."""

from decimal import Decimal, localcontext
import unittest

from fit_stableswap import _decimal_target


class StableSwapFitTests(unittest.TestCase):
    def test_positive_root_satisfies_whitepaper_invariant(self) -> None:
        amp = 100
        width = Decimal(1 << 40)
        D = 2 * width
        with localcontext() as ctx:
            ctx.prec = 70
            for u in (Decimal("0.5"), Decimal("1"), Decimal("1.5")):
                x = width * u
                y = width * _decimal_target(u, amp)
                lhs = 4 * amp * (x + y) + D
                rhs = 4 * amp * D + D**3 / (4 * x * y)
                self.assertLess(abs(lhs - rhs) / rhs, Decimal("1e-65"))

    def test_balanced_reserves_are_equal(self) -> None:
        with localcontext() as ctx:
            ctx.prec = 70
            self.assertLess(
                abs(_decimal_target(Decimal(1), 100) - 1), Decimal("1e-65")
            )


if __name__ == "__main__":
    unittest.main()
