import random
from fractions import Fraction as F

from perfis_minimax.extensoes import (
    compress_prior,
    effective_ambiguous_output_count,
    intervention_complementarity_example,
    metric_pair_certificate,
    metric_profile_coefficient,
    optimize_private_intervention_by_cuts,
    proportional_column_compression,
    scalar_profile_coefficient,
    separable_profile_coefficient,
)
from perfis_minimax.perfil import exact_obstruction_profile


def test_compressao_deterministica_preserva_cota_telescopica() -> None:
    rng = random.Random(20261212)
    for histories in range(3, 8):
        for _ in range(8):
            kernel = []
            for _history in range(histories):
                raw = [rng.randrange(1, 10) for _ in range(4)]
                kernel.append([F(value, sum(raw)) for value in raw])
            targets = [F(rng.randrange(-4, 5)) for _ in range(histories)]
            prior = [F(1, histories)] * histories
            for order in range(2, histories + 1):
                result = compress_prior(kernel, targets, prior, order)
                assert len(result["support"]) <= order
                assert result["value"] >= result["guaranteed_value"]
                assert result["factor"] == F(order - 1, histories - 1)
                assert all(
                    step["value_after"] >= step["guaranteed_after"]
                    for step in result["trace"]
                )


def test_compressao_proporcional_preserva_perfil_exato() -> None:
    kernel = [
        [F(1, 6), F(1, 3), F(1, 2), F(0)],
        [F(1, 9), F(2, 9), F(0), F(2, 3)],
        [F(1, 12), F(1, 6), F(3, 4), F(0)],
        [F(0), F(0), F(1, 4), F(3, 4)],
    ]
    targets = [F(0), F(1), F(2), F(3)]
    compressed = proportional_column_compression(kernel, targets)
    assert (0, 1) in compressed["classes"]
    assert compressed["original_outputs"] == 4
    assert compressed["compressed_outputs"] == 3
    original_profile = exact_obstruction_profile(kernel, targets)
    compressed_profile = exact_obstruction_profile(compressed["kernel"], targets)
    assert [row["risk"] for row in original_profile["rows"]] == [
        row["risk"] for row in compressed_profile["rows"]
    ]
    assert effective_ambiguous_output_count(kernel, targets) <= 3


def test_constantes_separavel_e_metrica() -> None:
    assert scalar_profile_coefficient(5, 10) == F(4, 9)
    assert separable_profile_coefficient(5, 10) == F(4, 9)
    assert metric_profile_coefficient(5, 10) == F(2, 9)


def test_certificado_pareado_metrico() -> None:
    weights = [F(1, 6), F(1, 3), F(1, 2)]
    points = [F(0), F(2), F(5)]
    distances = [[abs(left - right) for right in points] for left in points]
    result = metric_pair_certificate(weights, distances)
    assert result["randomized_target_loss"] == 2 * result["pair_value"]
    assert all(
        capacity <= weight
        for capacity, weight in zip(result["capacities"], weights)
    )


def test_beneficio_de_intervencao_nao_e_submodular() -> None:
    example = intervention_complementarity_example()
    assert example["risks"][()] == F(1, 2)
    assert example["risks"][(0,)] == F(1, 2)
    assert example["risks"][(1,)] == F(1, 2)
    assert example["risks"][(0, 1)] == 0
    assert not example["submodular"]


def test_geracao_de_cortes_encontra_intervencao_otima() -> None:
    kernel = [
        [F(1), F(0)],
        [F(1), F(0)],
        [F(0), F(1)],
        [F(0), F(1)],
    ]
    targets = [F(0), F(1), F(0), F(1)]
    result = optimize_private_intervention_by_cuts(
        kernel,
        targets,
        [F(1), F(1)],
        F(0),
    )
    assert result["optimal"]
    assert result["selected_outputs"] == (0, 1)
    assert result["cost"] == 2
    assert result["risk"] == 0
    assert result["iterations"] == 3
