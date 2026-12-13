from fractions import Fraction as F
from itertools import product

from certified_runtime import (
    BilateralDecision,
    bilateral_decision,
    certified_scheduler_choice,
    executable_bilateral_survivors,
    global_bilateral_gap,
)


def test_bilateral_decision_exhausts_all_three_lean_branches() -> None:
    observed: set[BilateralDecision] = set()
    for lower, upper, incumbent in product(range(-3, 4), repeat=3):
        result = bilateral_decision(lower, upper, incumbent)
        expected = (
            BilateralDecision.DISCARD
            if incumbent <= lower
            else BilateralDecision.ACCEPT
            if upper < incumbent
            else BilateralDecision.REFINE
        )
        assert result is expected
        observed.add(result)
    assert observed == set(BilateralDecision)


def test_runtime_fixture_matches_first_minimum_and_exact_gap() -> None:
    candidates = (0, 1, 2, 3)
    lower = {0: F(1, 3), 1: F(2, 5), 2: F(1, 2), 3: F(1, 3)}
    upper = {0: F(1, 2), 1: F(2, 5), 2: F(3, 4), 3: F(1, 2)}
    survivors = executable_bilateral_survivors(
        candidates, lower.__getitem__, upper.__getitem__, F(1, 2)
    )
    assert survivors == (0, 1, 3)
    assert global_bilateral_gap(
        survivors, lower.__getitem__, upper.__getitem__
    ) == F(1, 15)
    assert certified_scheduler_choice(
        survivors, lower.__getitem__, upper.__getitem__, F(1, 15)
    ) == 1
    assert certified_scheduler_choice(
        survivors, lower.__getitem__, upper.__getitem__, F(1, 16)
    ) is None


def test_empty_catalog_has_no_gap_or_choice() -> None:
    assert global_bilateral_gap((), lambda _: 0, lambda _: 0) is None
    assert certified_scheduler_choice((), lambda _: 0, lambda _: 0, 0) is None
