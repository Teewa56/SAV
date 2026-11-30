"""Generate exact Python reference vectors and run the Solidity differential suite."""

from __future__ import annotations

import json
import random
import subprocess
from pathlib import Path

try:
    from .certificate import generate_certificate
    from ..reference.fee_model import de_casteljau_ceil
except ImportError:  # direct script invocation
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "reference"))
    from certgen.certificate import generate_certificate
    from fee_model import de_casteljau_ceil


ROOT = Path(__file__).resolve().parents[2]
VECTOR_PATH = ROOT / "contracts" / "test" / "bernstein_vectors.json"


def controls_to_power(controls: list[int]) -> list[int]:
    """Convert integer Bernstein controls to exact power coefficients."""
    from math import comb

    degree = len(controls) - 1
    return [
        comb(degree, j)
        * sum((-1) ** (j - i) * comb(j, i) * controls[i] for i in range(j + 1))
        for j in range(degree + 1)
    ]


def certificate_vectors() -> list[dict[str, object]]:
    specs = [
        ([10_000, 9_000, 8_500], [0, 128], "125/16", "125/8", True),
        ([100, 98, 95], [0, 8], "1/2", "3/4", True),
        ([10_000, 9_000, 8_500], [0, 128], "126/16", "125/8", True),
        ([100, 98, 95], [0, 8], "1/2", "3/4", False),
    ]
    result = []
    for controls, domain, m, max_slope, require_convex in specs:
        generated = generate_certificate(
            {
                "domain": domain,
                "power_coefficients": controls_to_power(controls),
                "slope_bounds": {"m": m, "M": max_slope},
                "require_convex": require_convex,
            }
        )
        piece = generated["pieces"][0]
        m_num, m_den = (int(part) for part in m.split("/"))
        max_num, max_den = (int(part) for part in max_slope.split("/"))
        result.append(
            {
                "domain": domain,
                "controls": piece["coefficients"],
                "m_numerator": m_num,
                "m_denominator": m_den,
                "max_numerator": max_num,
                "max_denominator": max_den,
                "require_convex": require_convex,
                "valid": int(generated["valid"]),
            }
        )
    return result


def main() -> None:
    rng = random.Random(20261130)
    cases = []
    for degree, guard_bits, width, parameter_bits in (
        (1, 0, 1 << 8, 8),
        (2, 4, 1 << 6, 10),
        (5, 8, 1 << 7, 12),
        (8, 12, 1 << 8, 8),
        (12, 8, 1 << 4, 9),
    ):
        first = rng.randrange(-100_000, 100_001)
        controls = [first]
        for _ in range(degree):
            controls.append(controls[-1] - rng.randrange(1, 5_001))
        offsets = [0, width]
        offsets.extend(rng.randrange(width + 1) for _ in range(250))
        expected = [
            de_casteljau_ceil(controls, offset, width, parameter_bits, guard_bits)
            for offset in offsets
        ]
        cases.append(
            {
                "degree": degree,
                "width": width,
                "parameter_bits": parameter_bits,
                "guard_bits": guard_bits,
                "controls": controls,
                "offsets": offsets,
                "expected": expected,
            }
        )

    payload = {
        "case_count": len(cases),
        "cases": cases,
        "checker_case_count": len(certificate_vectors()),
        "checker_cases": certificate_vectors(),
    }
    VECTOR_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    subprocess.run(
        ["forge", "test", "--match-contract", "BernsteinCertTest"],
        cwd=ROOT,
        check=True,
    )
    print(f"Python-generated Solidity differential vectors: {sum(len(c['offsets']) for c in cases)}")


if __name__ == "__main__":
    main()
