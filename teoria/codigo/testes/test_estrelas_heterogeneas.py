import random
from fractions import Fraction as F
from itertools import combinations

from perfis_minimax.estrelas_heterogeneas import (
    approximate_order,
    certificate,
    exact_profile,
    global_prefix,
    global_witness_family,
    marginal,
    normal_form,
    residual,
    subset_ratio,
)


def brute_force_profile(weights, targets, center_scale, scales):
    leaves = len(weights)
    profile = [F(0)] * (leaves + 1)
    for cardinality in range(1, leaves + 1):
        profile[cardinality] = max(
            subset_ratio(
                weights,
                targets,
                subset,
                center_scale,
                scales,
            )
            for subset in combinations(range(leaves), cardinality)
        )
        profile[cardinality] = max(profile[cardinality - 1], profile[cardinality])
    return profile


def test_contraexemplo_e_ordem_critica() -> None:
    result = exact_profile([F(1, 20)] * 3 + [F(17, 20)], [1, 1, 1, 0])
    assert result["risk"] == F(3, 23)
    assert result["profile"][1] == F(1, 21)
    assert result["risk"] / result["profile"][1] == F(63, 23)
    assert result["critical_order"] == 4


def test_perfil_por_pontos_de_quebra_contra_enumeracao() -> None:
    rng = random.Random(20261209)
    for leaves in range(1, 8):
        for _ in range(20):
            raw = [rng.randrange(1, 10) for _ in range(leaves)]
            weights = [F(value, sum(raw)) for value in raw]
            targets = [
                F(rng.randrange(-5, 6), rng.randrange(1, 5))
                for _ in weights
            ]
            scales = [
                F(rng.randrange(1, 8), rng.randrange(1, 5))
                for _ in weights
            ]
            center_scale = F(rng.randrange(1, 8), rng.randrange(1, 5))
            result = exact_profile(weights, targets, center_scale, scales)
            assert result["profile"] == brute_force_profile(
                weights, targets, center_scale, scales
            )
            assert approximate_order(result["profile"]) == result["critical_order"]
            for cardinality, witness in enumerate(result["witnesses"]):
                verified = certificate(
                    weights,
                    targets,
                    witness,
                    center_scale,
                    scales,
                )
                assert verified["optimal"]
                assert verified["gap"] == 0
                assert verified["lower"] == result["profile"][cardinality]


def test_forma_normal_marginal_residual_e_empates() -> None:
    weights = [F(1, 2), F(1, 2)]
    targets = [F(1), F(1, 3)]
    data = normal_form(weights, targets)
    assert data["leaf_masses"] == weights
    assert data["relative_contrasts"] == targets
    assert marginal(weights, targets, (), 0) == subset_ratio(weights, targets, (0,))
    assert global_prefix(weights, targets)["risk"] == F(1, 3)
    assert residual(weights, targets, F(1, 3)) == 0
    family = global_witness_family(weights, targets)
    assert family["active"] == (0,)
    assert family["tied"] == (1,)
    assert family["ratio_maximizer_count"] == 2
    assert family["global_witness_count"] == 2


def test_invariancia_por_translacao_do_alvo_central() -> None:
    base = exact_profile([F(1, 2), F(1, 2)], [1, F(1, 3)])
    shifted = exact_profile(
        [F(1, 2), F(1, 2)],
        [4, F(10, 3)],
        center_target=3,
    )
    assert shifted["profile"] == base["profile"]
    assert shifted["risk"] == base["risk"]
    assert shifted["critical_order"] == base["critical_order"]

