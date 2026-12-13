from fractions import Fraction as F

from pom_audit.screening import exact_obstruction_profile
from run_core_certificates import (
    uniform_star_problem,
    uniform_star_profile_value,
    uniform_star_subset_certificate,
)


def test_uniform_star_closed_profile_by_exact_enumeration() -> None:
    for histories in range(2, 7):
        kernel, targets = uniform_star_problem(histories)
        profile = exact_obstruction_profile(kernel, targets)
        expected = [
            uniform_star_profile_value(histories, order)
            for order in range(1, histories + 1)
        ]
        assert [row["risk"] for row in profile["rows"]] == expected
        assert profile["global_risk"] == F(1, 2)
        assert profile["critical_order"] == histories


def test_uniform_star_explicit_certificates_for_eight_histories() -> None:
    certificates = [
        uniform_star_subset_certificate(8, order)
        for order in range(1, 9)
    ]
    assert [entry["risk"] for entry in certificates] == [
        F(order - 1, 8 + order - 2)
        for order in range(1, 9)
    ]
    assert certificates[1]["risk"] == F(1, 8)
    assert certificates[-1]["risk"] == F(1, 2)
    assert all(entry["certificate"]["gap"] == 0 for entry in certificates)
