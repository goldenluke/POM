from fractions import Fraction as F

from perfis_minimax.kernel_finito import (
    dual_bayes_certificate,
    support_witness_from_certificate,
    verify_minimax_certificate,
)
from perfis_minimax.minimax import solve_kernel
from perfis_minimax.perfil import exact_obstruction_profile


def test_certificado_primal_dual_exato() -> None:
    kernel = [
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 2), F(0), F(1, 2)],
        [F(0), F(1, 2), F(1, 2)],
    ]
    targets = [F(0), F(0), F(1)]
    decoder = [F(0), F(2, 3), F(2, 3)]
    prior = [F(1, 3)] * 3
    certificate = verify_minimax_certificate(kernel, targets, decoder, prior)
    assert certificate["optimal"]
    assert certificate["lower"] == certificate["upper"] == F(1, 3)
    assert certificate["gap"] == 0


def test_mediana_ponderada_coluna_a_coluna() -> None:
    kernel = [[F(1)], [F(1)], [F(1)]]
    targets = [F(0), F(2), F(5)]
    dual = dual_bayes_certificate(kernel, targets, [F(1, 4), F(1, 2), F(1, 4)])
    assert dual["bayes_decoder"] == [F(2)]
    assert dual["value"] == F(5, 4)


def test_suporte_dual_e_testemunha_preservam_o_valor() -> None:
    kernel = [
        [F(1, 2), F(1, 2)],
        [F(1), F(0)],
        [F(0), F(1)],
    ]
    targets = [F(0), F(1), F(1)]
    result = solve_kernel(kernel, targets)
    witness = support_witness_from_certificate(
        kernel, targets, result["decoder"], result["prior"]
    )
    assert witness["full_certificate"]["optimal"]
    assert witness["restricted_certificate"]["optimal"]
    assert witness["risk"] == F(1, 2)


def test_perfil_exato_distingue_mesmo_risco_global() -> None:
    targets = [F(0), F(0), F(1)]
    kernel_a = [
        [F(2, 3), F(1, 3), F(0)],
        [F(0), F(1), F(0)],
        [F(2, 3), F(0), F(1, 3)],
    ]
    kernel_b = [
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 2), F(0), F(1, 2)],
        [F(0), F(1, 2), F(1, 2)],
    ]
    profile_a = exact_obstruction_profile(kernel_a, targets)
    profile_b = exact_obstruction_profile(kernel_b, targets)
    values_a = [row["risk"] for row in profile_a["rows"]]
    values_b = [row["risk"] for row in profile_b["rows"]]
    assert profile_a["global_risk"] == profile_b["global_risk"] == F(1, 3)
    assert values_a == [F(0), F(1, 3), F(1, 3)]
    assert values_b == [F(0), F(1, 4), F(1, 3)]


def test_reconstrucao_conjunta_fecha_vertice_primal_dual() -> None:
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
    result = solve_kernel(kernel, targets, scales)
    certificate = verify_minimax_certificate(
        kernel,
        targets,
        result["decoder"],
        result["prior"],
        scales,
    )
    assert result["method"] == "active_exact_primal_dual_vertex"
    assert certificate["optimal"]
    assert certificate["gap"] == 0
