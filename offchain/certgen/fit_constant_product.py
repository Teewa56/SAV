"""Build and certify a degree-n polynomial approximation of 1/u on [1/2, 3/2].

The fit uses a truncated Chebyshev series with rationalized coefficients. A
uniform truncation/rationalization bound is computed with exact Fractions; the
additional at-most-half-ulp Bernstein-control quantization error is included.

Example:
    python3 offchain/certgen/fit_constant_product.py --degree 12 --scale-bits 40
"""

from __future__ import annotations

import argparse
import json
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt
from pathlib import Path
from typing import Sequence

try:
    from .certificate import (
        generate_certificate,
        power_to_bernstein,
        rational_text,
    )
    from ..reference.fee_model import exact_bernstein
except ImportError:  # direct script invocation
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "reference"))
    from certificate import generate_certificate, power_to_bernstein, rational_text
    from fee_model import exact_bernstein


def _add(a: Sequence[Fraction], b: Sequence[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * max(len(a), len(b))
    for i, value in enumerate(a):
        out[i] += value
    for i, value in enumerate(b):
        out[i] += value
    return out


def _scale(a: Sequence[Fraction], factor: Fraction) -> list[Fraction]:
    return [factor * value for value in a]


def _multiply_by_x(a: Sequence[Fraction]) -> list[Fraction]:
    """Multiply a polynomial in t by x = 2t - 1."""
    out = [Fraction(0)] * (len(a) + 1)
    for i, value in enumerate(a):
        out[i] -= value
        out[i + 1] += 2 * value
    return out


def rational_chebyshev_fit(degree: int, scale: int) -> tuple[list[Fraction], Fraction]:
    """Return scaled power coefficients and a uniform normalized error bound.

    For x = 2t - 1, 1/(1/2+t) = 2/(2+x). Its Chebyshev series is
      2/sqrt(3) * (1 + 2 sum_{k>=1} (-(2-sqrt(3)))^k T_k(x)).
    sqrt(3) is enclosed by exact rational endpoints from integer square root.
    """
    if degree < 1 or scale <= 0:
        raise ValueError("degree and scale must be positive")

    decimal_scale = 10**90
    sqrt_floor = isqrt(3 * decimal_scale * decimal_scale)
    sqrt_lo = Fraction(sqrt_floor, decimal_scale)
    sqrt_hi = Fraction(sqrt_floor + 1, decimal_scale)

    q_lo, q_hi = 2 - sqrt_hi, 2 - sqrt_lo
    a_lo, a_hi = 2 / sqrt_hi, 2 / sqrt_lo
    q = (q_lo + q_hi) / 2
    a = (a_lo + a_hi) / 2
    delta_q = max(q - q_lo, q_hi - q)
    delta_a = max(a - a_lo, a_hi - a)

    # T_0(2t-1) and T_1(2t-1).
    t_prev = [Fraction(1)]
    t_curr = [Fraction(-1), Fraction(2)]
    chebyshev_polys = [t_prev]
    if degree >= 1:
        chebyshev_polys.append(t_curr)
    for _ in range(1, degree):
        t_next = _add(_scale(_multiply_by_x(t_curr), Fraction(2)), _scale(t_prev, Fraction(-1)))
        chebyshev_polys.append(t_next)
        t_prev, t_curr = t_curr, t_next

    power = _scale(chebyshev_polys[0], a)
    for k in range(1, degree + 1):
        power = _add(power, _scale(chebyshev_polys[k], 2 * a * (-q) ** k))
    scaled_power = [scale * value for value in power]

    # Bound coefficient rationalization error uniformly for |T_k(x)| <= 1.
    q_bound = q_hi
    a_bound = a_hi
    rationalization = delta_a * (
        1 + 2 * sum(q_bound**k for k in range(1, degree + 1))
    ) + 2 * a_bound * delta_q * sum(
        k * q_bound ** (k - 1) for k in range(1, degree + 1)
    )
    truncation = 2 * a_bound * q_bound ** (degree + 1) / (1 - q_bound)
    return scaled_power, truncation + rationalization


def decimal_text(value: Fraction, places: int = 12) -> str:
    with localcontext() as ctx:
        ctx.prec = places + 20
        decimal_value = Decimal(value.numerator) / Decimal(value.denominator)
        return f"{decimal_value:.{places}g}"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=12)
    parser.add_argument("--scale-bits", type=int, default=40)
    parser.add_argument("--samples", type=int, default=10000)
    parser.add_argument("--output-prefix", type=Path, default=Path("examples/constant_product_d12"))
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("samples must be positive")

    scale = 1 << args.scale_bits
    width = scale
    left = scale // 2
    right = left + width
    power, normalized_error_bound = rational_chebyshev_fit(args.degree, scale)
    config = {
        "domain": [left, right],
        "power_coefficients": [rational_text(value) for value in power],
        "require_convex": True,
    }
    certificate = generate_certificate(config)
    if not certificate["valid"]:
        print(json.dumps(certificate, indent=2))
        return 1

    controls = certificate["pieces"][0]["coefficients"]
    sampled_max_error = Fraction(0)
    for index in range(args.samples + 1):
        target = Fraction(2 * scale * args.samples, args.samples + 2 * index)
        approx = exact_bernstein(controls, index, args.samples)
        sampled_max_error = max(sampled_max_error, abs(approx - target))

    # Bernstein basis functions are nonnegative and sum to one, so rounding
    # every exact control to an integer adds at most half an output ulp.
    quantization_bound = Fraction(1, 2)
    uniform_y_bound = scale * normalized_error_bound + quantization_bound
    m = Fraction(certificate["derived_m"])
    M = Fraction(certificate["derived_M"])
    parameter_bits = args.scale_bits
    guard_bits = 8
    degree = args.degree
    E = (
        Fraction(degree) * (1 - Fraction(1, 1 << parameter_bits))
        * Fraction(1, 1 << guard_bits)
        + 1 - Fraction(1, 1 << guard_bits)
    )
    report = {
        "target": "scale / u on u in [1/2, 3/2], approximating 1/u with Bernstein curve",
        "degree": degree,
        "domain": [left, right],
        "width": width,
        "scale_bits": args.scale_bits,
        "certificate_valid": certificate["valid"],
        "coefficients": controls,
        "m": rational_text(m),
        "m_decimal": decimal_text(m),
        "M": rational_text(M),
        "M_decimal": decimal_text(M),
        "guard_bits": guard_bits,
        "parameter_bits": parameter_bits,
        "E_k": rational_text(E),
        "E_k_decimal": decimal_text(E),
        "Delta_star": rational_text(E / m),
        "Delta_star_decimal": decimal_text(E / m),
        "uniform_approximation_error_bound_normalized": rational_text(
            normalized_error_bound + Fraction(1, 2 * scale)
        ),
        "uniform_approximation_error_bound_normalized_decimal": decimal_text(
            normalized_error_bound + Fraction(1, 2 * scale)
        ),
        "uniform_relative_error_bound_decimal": decimal_text(
            Fraction(3, 2) * (normalized_error_bound + Fraction(1, 2 * scale))
        ),
        "uniform_approximation_error_bound_y_ulps": rational_text(uniform_y_bound),
        "uniform_approximation_error_bound_y_ulps_decimal": decimal_text(uniform_y_bound),
        "sampled_max_error_y_ulps": rational_text(sampled_max_error),
        "sampled_max_error_y_ulps_decimal": decimal_text(sampled_max_error),
        "sample_count_intervals": args.samples,
        "fit_method": "degree-n truncated Chebyshev series with exact rational enclosure of sqrt(3)",
    }

    prefix = args.output_prefix
    prefix.parent.mkdir(parents=True, exist_ok=True)
    input_path = prefix.with_name(prefix.name + "_input.json")
    certificate_path = prefix.with_name(prefix.name + "_certificate.json")
    report_path = prefix.with_name(prefix.name + "_report.json")
    input_path.write_text(json.dumps(config, indent=2) + "\n")
    certificate_path.write_text(json.dumps(certificate, indent=2) + "\n")
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"degree {degree} certified: m={report['m_decimal']}, "
        f"M={report['M_decimal']}, E={report['E_k_decimal']}, "
        f"Delta*={report['Delta_star_decimal']}"
    )
    print(
        "uniform absolute error <= "
        f"{report['uniform_approximation_error_bound_y_ulps_decimal']} Y ulps; "
        "uniform relative error <= "
        f"{report['uniform_relative_error_bound_decimal']}"
    )
    print(
        f"sampled max error: {report['sampled_max_error_y_ulps_decimal']} Y ulps "
        f"({args.samples} intervals)"
    )
    print(f"wrote {input_path}, {certificate_path}, and {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
