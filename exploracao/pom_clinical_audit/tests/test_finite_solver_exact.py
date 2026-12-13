from fractions import Fraction as F

import pytest

import pom_audit.finite_solver_exact as exact_solver
from pom_audit.general_kernel import verify_solver_result


def known_gap_problem() -> tuple[list[list[F]], list[F], list[F]]:
    counts = [
        [0, 1, 4, 2, 0, 1],
        [3, 1, 1, 5, 0, 3],
        [3, 0, 1, 1, 5, 0],
        [5, 5, 3, 1, 0, 5],
        [5, 5, 4, 0, 2, 4],
        [3, 0, 2, 1, 3, 0],
    ]
    kernel = [
        [F(value, sum(row)) for value in row]
        for row in counts
    ]
    targets = [F(1), F(-3), F(-1), F(2), F(0), F(4)]
    scales = [F(2), F(2), F(2), F(2), F(1), F(3)]
    return kernel, targets, scales


def test_joint_primal_dual_vertex_reconstruction_closes_known_gap() -> None:
    kernel, targets, scales = known_gap_problem()
    result = exact_solver.solve_kernel_exact(
        kernel, targets, scales, require_exact=True
    )
    certificate = verify_solver_result(kernel, targets, result, scales)
    assert result["method"] == "active_exact_primal_dual_vertex"
    assert result["source_method"] == "sparse_normalized"
    assert certificate["optimal"]
    assert certificate["gap"] == 0


def test_failed_reconstruction_preserves_verified_positive_gap(monkeypatch) -> None:
    kernel, targets, scales = known_gap_problem()
    monkeypatch.setattr(
        exact_solver,
        "repair_exact_minimax_vertex",
        lambda *args, **kwargs: None,
    )
    result = exact_solver.solve_kernel_exact(kernel, targets, scales)
    certificate = verify_solver_result(kernel, targets, result, scales)
    assert result["method"] == "verified_positive_gap"
    assert not result["optimal"]
    assert not certificate["optimal"]
    assert certificate["gap"] > 0
    with pytest.raises(ArithmeticError, match="gap verificado"):
        exact_solver.solve_kernel_exact(
            kernel, targets, scales, require_exact=True
        )
