from fractions import Fraction as F
from itertools import combinations

import pytest

from pom_audit.general_kernel import dual_bayes_certificate
from pom_audit.screening import exact_obstruction_profile
from structural_theorems import (
    ambiguous_output_count,
    complete_pair_kernel,
    complete_power_pair_kernel,
    complete_subset_certificate,
    fixed_prior_stability_bound,
    graph_dual_formula,
    graph_pair_kernel,
    helly_critical_order_bound,
    maximum_clique_size,
    profile_milp_value,
    power_subset_certificate,
    vector_profile_coefficient,
)


def test_extremal_complete_graph_profile_is_exact() -> None:
    histories = 6
    for order in range(1, histories + 1):
        certificate = complete_subset_certificate(histories, range(order))
        assert certificate["risk"] == F(order - 1, 2 * (histories - 1))
        assert certificate["certificate"]["gap"] == 0


def test_power_loss_extremal_profiles_are_exact() -> None:
    for histories in range(2, 9):
        for power in (1, 2, 3):
            problem = complete_power_pair_kernel(histories, power)
            assert all(sum(row, F(0)) == 1 for row in problem["kernel"])
            for order in range(1, histories + 1):
                for subset in combinations(range(histories), order):
                    certificate = power_subset_certificate(
                        histories,
                        subset,
                        power,
                    )
                    assert certificate["risk"] == F(
                        order - 1,
                        (2**power) * (histories - 1),
                    )
                    assert certificate["gap"] == 0
                    assert certificate["optimal"]


def test_vector_profile_coefficient_specializes_and_decreases_with_dimension() -> None:
    assert vector_profile_coefficient(4, 9, 1) == F(3, 8)
    assert vector_profile_coefficient(4, 9, 2) == F(3, 28)
    assert vector_profile_coefficient(4, 9, 3) == F(1, 56)
    for dimension in range(1, 5):
        previous = F(1)
        for order in range(dimension + 1, 11):
            coefficient = vector_profile_coefficient(order, 10, dimension)
            assert coefficient <= 1
            assert coefficient >= previous or order == dimension + 1
            previous = coefficient


def test_graph_kernel_dual_has_closed_edge_formula() -> None:
    problem = graph_pair_kernel(5, [(0, 1), (1, 2), (2, 4), (0, 4)])
    prior = [F(1, 10), F(2, 10), F(3, 10), F(1, 10), F(3, 10)]
    exact = dual_bayes_certificate(
        problem["kernel"],
        problem["targets"],
        prior,
    )["value"]
    assert exact == graph_dual_formula(
        prior,
        problem["edges"],
        problem["edge_scale"],
    )


def test_clique_size_bruteforce_examples() -> None:
    cycle_five = [(index, (index + 1) % 5) for index in range(5)]
    assert maximum_clique_size(5, cycle_five) == 2
    k4_plus_isolate = list(combinations(range(4), 2))
    assert maximum_clique_size(5, k4_plus_isolate) == 4


def test_milp_matches_exact_profile_on_noncomplete_graph() -> None:
    problem = graph_pair_kernel(5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4)])
    profile = exact_obstruction_profile(
        problem["kernel"],
        problem["targets"],
    )
    for order, row in enumerate(profile["rows"], 1):
        milp = profile_milp_value(
            problem["kernel"],
            problem["targets"],
            order,
        )
        assert milp["value"] == pytest.approx(float(row["risk"]), abs=1e-8)


def test_universal_profile_bound_on_exact_examples() -> None:
    examples = [
        complete_pair_kernel(6),
        graph_pair_kernel(5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4)]),
        graph_pair_kernel(5, [(0, 1), (1, 2), (2, 3), (3, 4)]),
    ]
    for problem in examples:
        profile = exact_obstruction_profile(
            problem["kernel"],
            problem["targets"],
        )
        risks = [row["risk"] for row in profile["rows"]]
        for order in range(2, len(risks) + 1):
            for larger in range(order, len(risks) + 1):
                assert risks[order - 1] >= F(order - 1, larger - 1) * risks[larger - 1]


def test_ambiguous_dimension_helly_bound_covers_critical_order() -> None:
    problem = graph_pair_kernel(5, [(0, 1), (1, 2), (2, 0)])
    profile = exact_obstruction_profile(
        problem["kernel"],
        problem["targets"],
    )
    assert ambiguous_output_count(problem["kernel"], problem["targets"]) == 3
    assert profile["critical_order"] <= helly_critical_order_bound(
        problem["kernel"],
        problem["targets"],
    )


def test_fixed_prior_transfer_stability_bound() -> None:
    original_kernel = [
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 2), F(0), F(1, 2)],
        [F(0), F(1, 2), F(1, 2)],
    ]
    modified_kernel = [
        [F(3, 5), F(2, 5), F(0)],
        [F(2, 5), F(0), F(3, 5)],
        [F(0), F(3, 5), F(2, 5)],
    ]
    result = fixed_prior_stability_bound(
        original_kernel,
        [F(0), F(0), F(1)],
        modified_kernel,
        [F(0), F(1, 10), F(9, 10)],
        [F(1, 3)] * 3,
    )
    assert result["bound_verified"]
    assert result["absolute_difference"] <= result["epsilon"]
