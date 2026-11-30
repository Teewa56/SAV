"""Exact integer fee arithmetic and reference curve evaluators for SAV."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import comb
from typing import Sequence


@dataclass(frozen=True)
class ProportionalInputFee:
    """Fee rate r / B, rounded down in fee units and retained by the pool."""

    numerator: int
    denominator: int

    def __post_init__(self) -> None:
        if any(
            not isinstance(value, int) or isinstance(value, bool)
            for value in (self.numerator, self.denominator)
        ):
            raise ValueError("fee numerator and denominator must be integers")
        if self.denominator <= 0:
            raise ValueError("fee denominator must be positive")
        if not 0 <= self.numerator < self.denominator:
            raise ValueError("fee rate must satisfy 0 <= numerator < denominator")

    def fee(self, gross: int) -> int:
        self._check_amount(gross)
        return self.numerator * gross // self.denominator

    def net(self, gross: int) -> int:
        self._check_amount(gross)
        return gross - self.fee(gross)

    def gross_for_net(self, target_net: int) -> int:
        """Return the least gross amount whose net amount equals target_net.

        For 0 <= r < B, net(q) is non-decreasing with steps of zero or one,
        starts at zero, and is unbounded, so every nonnegative net amount occurs.
        """
        self._check_amount(target_net)
        lo, hi = 0, max(1, target_net)
        while self.net(hi) < target_net:
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if self.net(mid) < target_net:
                lo = mid + 1
            else:
                hi = mid
        if self.net(lo) != target_net:
            raise AssertionError("net map skipped an integer amount")
        return lo

    @staticmethod
    def _check_amount(amount: int) -> None:
        if not isinstance(amount, int) or isinstance(amount, bool) or amount < 0:
            raise ValueError("amount must be a nonnegative integer")


def exact_bernstein(
    coefficients: Sequence[int | Fraction], offset: int | Fraction, width: int
) -> Fraction:
    """Evaluate a Bernstein polynomial exactly at x = offset / width."""
    if width <= 0:
        raise ValueError("width must be positive")
    t = Fraction(offset, width)
    if not 0 <= t <= 1:
        raise ValueError("offset must lie in [0, width]")
    degree = len(coefficients) - 1
    if degree < 0:
        raise ValueError("at least one coefficient is required")
    return sum(
        Fraction(coefficients[i])
        * comb(degree, i)
        * t**i
        * (1 - t) ** (degree - i)
        for i in range(degree + 1)
    )


def ceil_div(numerator: int, denominator: int) -> int:
    if denominator <= 0:
        raise ValueError("denominator must be positive")
    return -((-numerator) // denominator)


def de_casteljau_ceil(
    coefficients: Sequence[int],
    offset: int,
    width: int,
    parameter_bits: int,
    guard_bits: int,
) -> int:
    """Mirror the integer evaluator: ceil each level and the final conversion."""
    if not coefficients:
        raise ValueError("at least one coefficient is required")
    if width <= 0 or width & (width - 1):
        raise ValueError("width must be a positive power of two")
    if not 0 <= offset <= width:
        raise ValueError("offset must lie in [0, width]")
    width_bits = width.bit_length() - 1
    if parameter_bits < width_bits:
        raise ValueError("parameter_bits must be at least log2(width)")
    if guard_bits < 0:
        raise ValueError("guard_bits must be nonnegative")

    parameter = offset << (parameter_bits - width_bits)
    denominator = 1 << parameter_bits
    work = [coefficient << guard_bits for coefficient in coefficients]
    while len(work) > 1:
        work = [
            work[i]
            + ceil_div(parameter * (work[i + 1] - work[i]), denominator)
            for i in range(len(work) - 1)
        ]
    return ceil_div(work[0], 1 << guard_bits)
