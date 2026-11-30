"""Exact-rational Bernstein certificate generator for SAV.

Input polynomials are given in the local normalized parameter t in [0, 1].
Their coefficients and the domain endpoints use exact integer/rational values.
The emitted integer Bernstein controls define the certified curve.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction
from math import comb
from pathlib import Path
from typing import Any


def parse_fraction(value: Any) -> Fraction:
    if isinstance(value, bool):
        raise ValueError("boolean is not a rational number")
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        return Fraction(value)
    raise ValueError(f"expected integer or rational string, got {value!r}")


def rational_text(value: Fraction) -> str:
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


def round_ties_even(value: Fraction) -> int:
    """Round an exact rational to the nearest integer, ties to even."""
    sign = -1 if value < 0 else 1
    numerator = abs(value.numerator)
    quotient, remainder = divmod(numerator, value.denominator)
    doubled = 2 * remainder
    if doubled > value.denominator or (
        doubled == value.denominator and quotient % 2 == 1
    ):
        quotient += 1
    return sign * quotient


def power_to_bernstein(power: list[Fraction]) -> list[Fraction]:
    """Convert sum(a_j*t^j) to degree-n Bernstein controls exactly."""
    if not power:
        raise ValueError("power coefficient list cannot be empty")
    degree = len(power) - 1
    return [
        sum(
            Fraction(comb(i, j), comb(degree, j)) * power[j]
            for j in range(i + 1)
        )
        for i in range(degree + 1)
    ]


def make_piece(
    raw: dict[str, Any],
    required_m: Fraction | None,
    required_M: Fraction | None,
    require_convex: bool,
) -> dict[str, Any]:
    domain = raw.get("domain")
    if not isinstance(domain, list) or len(domain) != 2:
        raise ValueError("each piece needs domain: [left, right]")
    exact_endpoints = [parse_fraction(v) for v in domain]
    if any(value.denominator != 1 for value in exact_endpoints):
        raise ValueError("domain endpoints must be integer grid coordinates")
    left, right = (value.numerator for value in exact_endpoints)
    width = right - left
    if width <= 0:
        raise ValueError("piece domain must have positive integer width")
    if width & (width - 1):
        raise ValueError("piece width must be a power of two under decision D7")

    raw_power = raw.get("power_coefficients")
    if not isinstance(raw_power, list) or not raw_power:
        raise ValueError("each piece needs nonempty power_coefficients")
    power = [parse_fraction(v) for v in raw_power]
    exact_controls = power_to_bernstein(power)
    controls = [round_ties_even(value) for value in exact_controls]
    degree = len(controls) - 1
    if degree < 1:
        raise ValueError("degree-zero pieces cannot certify a strictly decreasing curve")

    first_differences = [controls[i + 1] - controls[i] for i in range(degree)]
    slopes = [Fraction(degree * diff, width) for diff in first_differences]
    second_differences = [
        controls[i + 2] - 2 * controls[i + 1] + controls[i]
        for i in range(max(0, degree - 1))
    ]

    monotone = all(diff <= 0 for diff in first_differences)
    convex = all(diff >= 0 for diff in second_differences)
    strictly_decreasing = all(diff < 0 for diff in first_differences)
    if strictly_decreasing:
        slope_m = min(-slope for slope in slopes)
        slope_M = max(-slope for slope in slopes)
    else:
        slope_m = None
        slope_M = None

    if required_m is None and required_M is None:
        slope_bounds_valid = strictly_decreasing
    else:
        slope_bounds_valid = (
            required_m is not None
            and required_M is not None
            and required_m > 0
            and required_M >= required_m
            and all(-required_M <= slope <= -required_m for slope in slopes)
        )

    checks = {
        "nonincreasing_controls": monotone,
        "strictly_negative_control_slopes": strictly_decreasing,
        "convex_controls": convex,
        "convexity_requirement": convex or not require_convex,
        "requested_slope_bounds": slope_bounds_valid,
    }
    valid = all(
        checks[name]
        for name in (
            "nonincreasing_controls",
            "strictly_negative_control_slopes",
            "convexity_requirement",
            "requested_slope_bounds",
        )
    )
    return {
        "domain": [left, right],
        "width": width,
        "degree": degree,
        "coefficients": controls,
        "source_power_coefficients": [rational_text(v) for v in power],
        "rounded_control_values": [rational_text(v) for v in exact_controls],
        "max_control_rounding_error": rational_text(
            max(abs(value - rounded) for value, rounded in zip(exact_controls, controls))
        ),
        "slopes": [rational_text(v) for v in slopes],
        "second_differences": second_differences,
        "derived_m": rational_text(slope_m) if slope_m is not None else None,
        "derived_M": rational_text(slope_M) if slope_M is not None else None,
        "checks": checks,
        "valid": valid,
    }


def generate_certificate(config: dict[str, Any]) -> dict[str, Any]:
    raw_pieces = config.get("pieces")
    if raw_pieces is None:
        raw_pieces = [
            {
                "domain": config.get("domain"),
                "power_coefficients": config.get("power_coefficients"),
            }
        ]
    if not isinstance(raw_pieces, list) or not raw_pieces:
        raise ValueError("configuration needs a nonempty pieces list")

    required = config.get("slope_bounds")
    if required is None:
        required_m = required_M = None
    else:
        required_m = parse_fraction(required["m"])
        required_M = parse_fraction(required["M"])
        if required_m <= 0 or required_M < required_m:
            raise ValueError("slope bounds must satisfy 0 < m <= M")
    require_convex = bool(config.get("require_convex", True))

    pieces = [
        make_piece(raw, required_m, required_M, require_convex)
        for raw in raw_pieces
    ]

    ordered_domains = all(
        pieces[i]["domain"][1] == pieces[i + 1]["domain"][0]
        for i in range(len(pieces) - 1)
    )
    equal_joints = all(
        pieces[i]["coefficients"][-1] == pieces[i + 1]["coefficients"][0]
        for i in range(len(pieces) - 1)
    )
    c0 = ordered_domains and equal_joints
    all_piece_checks = all(piece["valid"] for piece in pieces)
    slope_magnitudes = [
        -Fraction(slope)
        for piece in pieces
        for slope in piece["slopes"]
        if Fraction(slope) < 0
    ]
    has_strict_slope_everywhere = all(
        piece["checks"]["strictly_negative_control_slopes"] for piece in pieces
    )
    derived_m = min(slope_magnitudes) if has_strict_slope_everywhere else None
    derived_M = max(slope_magnitudes) if has_strict_slope_everywhere else None

    errors = []
    if not ordered_domains:
        errors.append("piece domains must be contiguous and ordered")
    if not equal_joints:
        errors.append("adjacent pieces do not have equal integer endpoint controls")
    for index, piece in enumerate(pieces):
        for check, passed in piece["checks"].items():
            if check == "convex_controls" and not require_convex:
                continue
            if not passed:
                errors.append(f"piece {index}: failed {check}")

    return {
        "format_version": 1,
        "coefficient_rounding": "nearest integer, ties to even",
        "curve_is_defined_by_emitted_integer_coefficients": True,
        "pieces": pieces,
        "joint_c0": c0,
        "derived_m": rational_text(derived_m) if derived_m is not None else None,
        "derived_M": rational_text(derived_M) if derived_M is not None else None,
        "errors": errors,
        "valid": all_piece_checks and c0,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON input specification")
    parser.add_argument("-o", "--output", type=Path, help="write JSON certificate here")
    args = parser.parse_args()

    try:
        config = json.loads(args.input.read_text())
        certificate = generate_certificate(config)
    except (OSError, json.JSONDecodeError, KeyError, TypeError, ValueError) as exc:
        parser.error(str(exc))

    rendered = json.dumps(certificate, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    else:
        print(rendered, end="")
    return 0 if certificate["valid"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
