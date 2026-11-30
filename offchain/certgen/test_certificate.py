"""Small exact tests for certificate conversion and checks."""

from fractions import Fraction
import unittest

from certificate import generate_certificate, power_to_bernstein, round_ties_even


class CertificateTests(unittest.TestCase):
    def test_power_to_bernstein_is_exact(self) -> None:
        self.assertEqual(
            power_to_bernstein([Fraction(10000), Fraction(-2000), Fraction(500)]),
            [Fraction(10000), Fraction(9000), Fraction(8500)],
        )

    def test_rounding_is_ties_to_even(self) -> None:
        self.assertEqual(round_ties_even(Fraction(5, 2)), 2)
        self.assertEqual(round_ties_even(Fraction(7, 2)), 4)
        self.assertEqual(round_ties_even(Fraction(-5, 2)), -2)

    def test_single_piece_and_requested_slopes(self) -> None:
        result = generate_certificate(
            {
                "domain": [0, 128],
                "power_coefficients": ["10000", "-2000", "500"],
                "slope_bounds": {"m": "125/16", "M": "125/8"},
            }
        )
        self.assertTrue(result["valid"])
        self.assertEqual(result["pieces"][0]["coefficients"], [10000, 9000, 8500])
        self.assertEqual(result["derived_m"], "125/16")
        self.assertEqual(result["derived_M"], "125/8")

    def test_convexity_can_be_explicitly_disabled(self) -> None:
        result = generate_certificate(
            {
                "domain": [0, 8],
                "power_coefficients": ["100", "-4", "-1"],
                "slope_bounds": {"m": "1/2", "M": "3/4"},
                "require_convex": False,
            }
        )
        self.assertTrue(result["valid"])
        self.assertFalse(result["pieces"][0]["checks"]["convex_controls"])
        self.assertTrue(result["pieces"][0]["checks"]["convexity_requirement"])

    def test_piecewise_c0_is_checked_on_emitted_integer_controls(self) -> None:
        result = generate_certificate(
            {
                "pieces": [
                    {"domain": [0, 1], "power_coefficients": ["10", "-2"]},
                    {"domain": [1, 2], "power_coefficients": ["8", "-1"]},
                ]
            }
        )
        self.assertTrue(result["valid"])
        self.assertTrue(result["joint_c0"])
        self.assertEqual(result["derived_m"], "1")
        self.assertEqual(result["derived_M"], "2")

    def test_discontinuous_joint_is_rejected(self) -> None:
        result = generate_certificate(
            {
                "pieces": [
                    {"domain": [0, 1], "power_coefficients": ["10", "-2"]},
                    {"domain": [1, 2], "power_coefficients": ["9", "-1"]},
                ]
            }
        )
        self.assertFalse(result["valid"])
        self.assertFalse(result["joint_c0"])

    def test_increasing_curve_is_rejected(self) -> None:
        result = generate_certificate(
            {"domain": [0, 8], "power_coefficients": ["1", "2"]}
        )
        self.assertFalse(result["valid"])
        self.assertFalse(result["pieces"][0]["checks"]["nonincreasing_controls"])

    def test_domain_endpoints_must_be_integer_grid_points(self) -> None:
        with self.assertRaisesRegex(ValueError, "integer grid coordinates"):
            generate_certificate(
                {"domain": [0, "1/2"], "power_coefficients": ["10", "-2"]}
            )

    def test_width_must_match_power_of_two_domain_decision(self) -> None:
        with self.assertRaisesRegex(ValueError, "power of two"):
            generate_certificate(
                {"domain": [0, 100], "power_coefficients": ["10", "-2"]}
            )


if __name__ == "__main__":
    unittest.main()
