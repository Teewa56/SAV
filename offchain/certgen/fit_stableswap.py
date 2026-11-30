"""Fit and certify a two-coin StableSwap invariant on a bounded domain.

Uses the whitepaper invariant with n=2, fixed D=2W and amplification A.
The positive quadratic root gives y as a function of x. A degree-n Chebyshev
interpolant is converted to rational power coefficients and passed through the
SAV exact Bernstein certificate generator. Approximation quality is sampled;
the Bernstein shape certificate itself is exact.

Example:
    python3 offchain/certgen/fit_stableswap.py --degree 12 --scale-bits 40 --amp 100
"""

from __future__ import annotations

import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb
from pathlib import Path
from typing import Sequence

import numpy as np

try:
    from .certificate import generate_certificate, rational_text
except ImportError:  # direct script invocation
    from certificate import generate_certificate, rational_text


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
    out = [Fraction(0)] * (len(a) + 1)
    for i, value in enumerate(a):
        out[i] -= value
        out[i + 1] += 2 * value  # x = 2t - 1
    return out


def _stable_y_normalized(u: float, amp: float) -> float:
    # For n=2, D=2W, x=W*u, y=W*v, the whitepaper invariant reduces to
    # v^2 + (u + 1/(2A) - 2)v - 1/(2Au) = 0.
    b = u + 1 / (2 * amp) - 2
    return (-b + np.sqrt(b * b + 2 / (amp * u))) / 2


def _decimal_target(u: Decimal, amp: int) -> Decimal:
    b = u + Decimal(1) / (2 * amp) - 2
    discriminant = b * b + Decimal(2) / (amp * u)
    return (-b + discriminant.sqrt()) / 2


def _power_from_chebyshev(coefficients: Sequence[float], scale: int) -> list[Fraction]:
    degree = len(coefficients) - 1
    cheb = [[Fraction(1)]]
    if degree:
        cheb.append([Fraction(-1), Fraction(2)])  # T_1(2t-1)
    for _ in range(1, degree):
        cheb.append(
            _add(
                _scale(_multiply_by_x(cheb[-1]), Fraction(2)),
                _scale(cheb[-2], Fraction(-1)),
            )
        )

    power = [Fraction(0)]
    for coefficient, polynomial in zip(coefficients, cheb):
        # The numerical interpolation is rationalized to a denominator far
        # finer than one output ulp after scaling by W.
        rational_coefficient = Fraction(float(coefficient)).limit_denominator(10**18)
        power = _add(power, _scale(polynomial, rational_coefficient))
    return [scale * coefficient for coefficient in power]


def _decimal_bernstein(controls: Sequence[int], t: Decimal) -> Decimal:
    degree = len(controls) - 1
    one_minus_t = 1 - t
    return sum(
        Decimal(controls[i] * comb(degree, i))
        * (Decimal(1) if i == 0 else t**i)
        * (Decimal(1) if degree == i else one_minus_t ** (degree - i))
        for i in range(degree + 1)
    )


def _fraction_decimal(value: Fraction) -> str:
    with localcontext() as ctx:
        ctx.prec = 18
        return str(Decimal(value.numerator) / Decimal(value.denominator))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=12)
    parser.add_argument("--scale-bits", type=int, default=40)
    parser.add_argument("--amp", type=int, default=100, help="whitepaper amplification A")
    parser.add_argument("--samples", type=int, default=10000)
    parser.add_argument("--output-prefix", type=Path, default=Path("examples/stableswap_d12"))
    args = parser.parse_args()
    if args.degree < 1 or args.scale_bits < 2 or args.amp <= 0 or args.samples < 1:
        parser.error("degree, scale-bits, amp, and samples must be positive (scale-bits >= 2)")

    scale = 1 << args.scale_bits
    width = scale
    left = scale // 2
    right = left + width
    cheb_coefficients = np.polynomial.chebyshev.chebinterpolate(
        lambda z: _stable_y_normalized((np.asarray(z) + 2) / 2, args.amp),
        args.degree,
    )
    power = _power_from_chebyshev(cheb_coefficients, scale)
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
    m = Fraction(certificate["derived_m"])
    M = Fraction(certificate["derived_M"])
    parameter_bits = args.scale_bits
    guard_bits = 8
    E = (
        Fraction(args.degree) * (1 - Fraction(1, 1 << parameter_bits))
        * Fraction(1, 1 << guard_bits)
        + 1 - Fraction(1, 1 << guard_bits)
    )
    sampled_max_error = Decimal(0)
    sampled_max_relative_error = Decimal(0)
    with localcontext() as ctx:
        ctx.prec = 70
        for index in range(args.samples + 1):
            t = Decimal(index) / args.samples
            u = Decimal(1) / 2 + t
            target = Decimal(scale) * _decimal_target(u, args.amp)
            approximation = _decimal_bernstein(controls, t)
            absolute_error = abs(approximation - target)
            sampled_max_error = max(sampled_max_error, absolute_error)
            sampled_max_relative_error = max(
                sampled_max_relative_error, absolute_error / target
            )

    report = {
        "target": "two-coin StableSwap invariant; n=2; D=2W; fixed amplification A",
        "invariant": "A*4*(x+y)+D = A*D*4 + D^3/(4*x*y)",
        "amplification_A": args.amp,
        "degree": args.degree,
        "domain": [left, right],
        "width": width,
        "scale_bits": args.scale_bits,
        "certificate_valid": certificate["valid"],
        "coefficients": controls,
        "m": rational_text(m),
        "m_decimal": _fraction_decimal(m),
        "M": rational_text(M),
        "M_decimal": _fraction_decimal(M),
        "guard_bits": guard_bits,
        "parameter_bits": parameter_bits,
        "E_k": rational_text(E),
        "E_k_decimal": _fraction_decimal(E),
        "Delta_star": rational_text(E / m),
        "Delta_star_decimal": _fraction_decimal(E / m),
        "sampled_max_error_y_ulps": str(sampled_max_error),
        "sampled_max_relative_error": str(sampled_max_relative_error),
        "sample_count_intervals": args.samples,
        "fit_method": "degree-n Chebyshev interpolation; coefficients rationalized before Bernstein certification",
        "approximation_error_status": "sampled only; Bernstein shape certificate is exact",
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
        f"StableSwap A={args.amp}, degree {args.degree} certified: "
        f"m={report['m_decimal']}, M={report['M_decimal']}, "
        f"E={report['E_k_decimal']}, Delta*={report['Delta_star_decimal']}"
    )
    print(
        f"sampled errors: {sampled_max_error} Y ulps absolute, "
        f"{sampled_max_relative_error} relative ({args.samples} intervals)"
    )
    print(f"wrote {input_path}, {certificate_path}, and {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
