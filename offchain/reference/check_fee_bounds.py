"""Deterministic randomized checks of fee-adjusted SAV bounds.

Run from the repository root:
    python3 offchain/reference/check_fee_bounds.py
"""

from __future__ import annotations

import random
from fractions import Fraction

try:
    from .fee_model import ProportionalInputFee, de_casteljau_ceil, exact_bernstein
except ImportError:  # direct script invocation
    from fee_model import ProportionalInputFee, de_casteljau_ceil, exact_bernstein


def largest_feasible_y_in(g, x: int, net_y: int) -> int:
    threshold = g(x) + net_y
    if g(x) > threshold:
        raise AssertionError("zero output must be feasible")
    if g(0) <= threshold:
        return x
    lo, hi = 0, x  # P(lo) is true; P(hi) is false.
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if g(x - mid) <= threshold:
            lo = mid
        else:
            hi = mid
    return lo


def minimal_net_x_for_exact_out(g, x: int, dy_out: int, width: int) -> int:
    threshold = g(x) - dy_out
    for net_x in range(width - x + 1):
        if g(x + net_x) <= threshold:
            return net_x
    raise ValueError("requested output exceeds domain liquidity")


def main() -> None:
    rng = random.Random(20261130)
    width = 1 << 12
    coefficients = [4 * width, 3 * width]  # g(t) = 4W - Wt, so |g'| = 1
    parameter_bits = width.bit_length() - 1
    guard_bits = 8
    # For this degree-one evaluator the general formula is below 1; E=1 is a
    # simple exact rational upper bound for all checked points.
    E = Fraction(1)
    m = M = Fraction(1)
    fee = ProportionalInputFee(30, 1000)

    def exact(offset: int | Fraction) -> Fraction:
        return exact_bernstein(coefficients, offset, width)

    def computed(offset: int) -> int:
        return de_casteljau_ceil(
            coefficients, offset, width, parameter_bits, guard_bits
        )

    exact_in_count = 0
    y_in_count = 0
    exact_out_count = 0
    fee_positive_count = 0
    for _ in range(2500):
        # Exact-in X: price on net input, move reserves by gross input.
        x = rng.randrange(0, width - 1)
        gross_x = rng.randrange(1, width - x + 1)
        net_x = fee.net(gross_x)
        phi_x = gross_x - net_x
        fee_positive_count += phi_x > 0
        dy = computed(x) - computed(x + net_x)
        err_gross = dy - (exact(x) - exact(x + gross_x))
        assert -M * phi_x - E <= err_gross <= -m * phi_x + E
        err_net = dy - (exact(x) - exact(x + net_x))
        assert abs(err_net) <= E

        start_y = computed(x) + 3
        end_slack = start_y - dy - computed(x + gross_x)
        start_slack = start_y - computed(x)
        assert end_slack >= start_slack
        assert end_slack - start_slack >= max(Fraction(0), m * phi_x - E)
        exact_in_count += 1

        # Y-in: predicate uses net input; all gross input enters the reserve.
        x = rng.randrange(width // 2, width)
        gross_y = rng.randrange(1, min(width // 4, 1000) + 1)
        net_y = fee.net(gross_y)
        phi_y = gross_y - net_y
        k = largest_feasible_y_in(computed, x, net_y)
        assert computed(x - k) <= computed(x) + net_y
        if k < x:
            assert computed(x - (k + 1)) > computed(x) + net_y
        slack_gain_y = gross_y - (computed(x - k) - computed(x))
        assert slack_gain_y >= phi_y

        k_net_star = Fraction(net_y)
        k_gross_star = Fraction(gross_y)
        err_k = Fraction(k) - k_gross_star
        assert -(E + phi_y) / m - 1 < err_k <= E / m - phi_y / M
        rho_y = exact(x - k) - exact(x) - gross_y
        assert -(E + M) - phi_y < rho_y <= E - phi_y
        y_in_count += 1

        # Exact-output Y: find the minimal feasible net X amount, then charge
        # the least gross amount that produces that net amount.
        x = rng.randrange(0, width // 3)
        dy_out = rng.randrange(1, max(2, width // 4))
        try:
            net_required = minimal_net_x_for_exact_out(computed, x, dy_out, width)
        except ValueError:
            continue
        gross_required = fee.gross_for_net(net_required)
        phi_required = gross_required - net_required
        if x + gross_required > width:
            continue
        assert fee.net(gross_required) == net_required
        assert gross_required == 0 or fee.net(gross_required - 1) < net_required
        assert computed(x + net_required) <= computed(x) - dy_out
        if net_required > 0:
            assert computed(x + net_required - 1) > computed(x) - dy_out

        start_y = computed(x) + 5
        end_slack = start_y - dy_out - computed(x + gross_required)
        start_slack = start_y - computed(x)
        assert end_slack >= start_slack
        assert end_slack - start_slack >= max(
            Fraction(0), m * phi_required - E
        )

        dx_star = Fraction(dy_out)  # exact for this unit-slope curve
        err_dx = Fraction(gross_required) - dx_star
        assert phi_required - E / m <= err_dx < phi_required + E / m + 1
        rho_x = exact(x + gross_required) - exact(x) + dy_out
        assert -(E + M) - M * phi_required < rho_x <= E - m * phi_required
        exact_out_count += 1

    assert fee_positive_count > 0
    print(f"fee arithmetic: rate={fee.numerator}/{fee.denominator}")
    print(f"exact-in X gross-quote and slack checks: {exact_in_count}")
    print(f"Y-in inverse quote and slack checks: {y_in_count}")
    print(f"exact-out Y inverse quote and slack checks: {exact_out_count}")
    print(f"trades with a nonzero rounded fee: {fee_positive_count}")


if __name__ == "__main__":
    main()
