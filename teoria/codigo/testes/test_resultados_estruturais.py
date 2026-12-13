from fractions import Fraction as F
from itertools import combinations

from perfis_minimax.kernel_finito import dual_bayes_certificate
from perfis_minimax.perfil import exact_obstruction_profile
from perfis_minimax.resultados_estruturais import (
    bayes_preserving_fusion_characterization,
    binary_star_profile,
    compress_prior_by_pair_graph,
    critical_order_garbling_examples,
    critical_order_instability_example,
    deficiency_profile_certificate,
    ambiguous_output_count,
    complete_pair_kernel,
    complete_power_pair_kernel,
    complete_subset_certificate,
    extended_profile_is_admissible,
    extremal_block_envelope,
    extremal_support_rigidity_certificate,
    exact_three_history_profile_kernel,
    five_history_weighted_profile,
    fixed_prior_stability_bound,
    graph_dual_formula,
    graph_pair_kernel,
    helly_critical_order_bound,
    inverse_extremal_block_kernel,
    maximum_clique_size,
    metric_pair_sharp_example,
    metric_scalar_counterexample,
    minimum_enlarged_action_dimension,
    profile_milp_value,
    power_subset_certificate,
    subset_sum_private_intervention_instance,
    scalar_profile_graph_envelope,
    local_rank_profile_bound,
    vector_profile_coefficient,
    vector_extended_profile_is_admissible,
    vector_extremal_block_envelope,
    weighted_hypergraph_density_profile,
    weighted_vertex_density_profile,
    weighted_exact_density_profile,
)


def test_construcao_extremal_completa() -> None:
    histories = 6
    for order in range(1, histories + 1):
        result = complete_subset_certificate(histories, range(order))
        assert result["risk"] == F(order - 1, 2 * (histories - 1))
        assert result["certificate"]["gap"] == 0


def test_construcoes_de_potencia() -> None:
    for histories in range(2, 8):
        for power in (1, 2, 3):
            problem = complete_power_pair_kernel(histories, power)
            assert all(sum(row, F(0)) == 1 for row in problem["kernel"])
            for order in range(1, histories + 1):
                result = power_subset_certificate(histories, range(order), power)
                assert result["risk"] == F(
                    order - 1, (2**power) * (histories - 1)
                )
                assert result["gap"] == 0


def test_coeficiente_vetorial() -> None:
    assert vector_profile_coefficient(4, 9, 1) == F(3, 8)
    assert vector_profile_coefficient(4, 9, 2) == F(3, 28)
    assert vector_profile_coefficient(4, 9, 3) == F(1, 56)


def test_formula_dual_do_grafo_e_cliques() -> None:
    problem = graph_pair_kernel(5, [(0, 1), (1, 2), (2, 4), (0, 4)])
    prior = [F(1, 10), F(2, 10), F(3, 10), F(1, 10), F(3, 10)]
    exact = dual_bayes_certificate(
        problem["kernel"], problem["targets"], prior
    )["value"]
    assert exact == graph_dual_formula(prior, problem["edges"], problem["edge_scale"])
    cycle = [(index, (index + 1) % 5) for index in range(5)]
    assert maximum_clique_size(5, cycle) == 2
    assert maximum_clique_size(5, list(combinations(range(4), 2))) == 4


def test_milp_coincide_com_perfil_exato() -> None:
    problem = graph_pair_kernel(5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4)])
    profile = exact_obstruction_profile(problem["kernel"], problem["targets"])
    for order, row in enumerate(profile["rows"], 1):
        result = profile_milp_value(problem["kernel"], problem["targets"], order)
        assert abs(result["value"] - float(row["risk"])) <= 1e-8


def test_cota_universal_e_limite_de_helly() -> None:
    problem = complete_pair_kernel(6)
    profile = exact_obstruction_profile(problem["kernel"], problem["targets"])
    risks = [row["risk"] for row in profile["rows"]]
    for order in range(2, len(risks) + 1):
        for larger in range(order, len(risks) + 1):
            assert risks[order - 1] >= F(order - 1, larger - 1) * risks[larger - 1]
    sparse = graph_pair_kernel(5, [(0, 1), (1, 2), (2, 0)])
    sparse_profile = exact_obstruction_profile(sparse["kernel"], sparse["targets"])
    assert ambiguous_output_count(sparse["kernel"], sparse["targets"]) == 3
    assert sparse_profile["critical_order"] <= helly_critical_order_bound(
        sparse["kernel"], sparse["targets"]
    )


def test_estabilidade_de_prior_fixo() -> None:
    original = [
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 2), F(0), F(1, 2)],
        [F(0), F(1, 2), F(1, 2)],
    ]
    modified = [
        [F(3, 5), F(2, 5), F(0)],
        [F(2, 5), F(0), F(3, 5)],
        [F(0), F(3, 5), F(2, 5)],
    ]
    result = fixed_prior_stability_bound(
        original,
        [F(0), F(0), F(1)],
        modified,
        [F(0), F(1, 10), F(9, 10)],
        [F(1, 3)] * 3,
    )
    assert result["bound_verified"]
    assert result["absolute_difference"] <= result["epsilon"]


def test_realizabilidade_ampliada_por_blocos_extremais() -> None:
    requested = [F(0), F(1), F(3, 2), F(2)]
    assert extended_profile_is_admissible(requested)
    assert not extended_profile_is_admissible([F(0), F(1), F(3)])
    problem = inverse_extremal_block_kernel(requested)
    assert problem["expanded_histories"] == 9
    assert problem["expected_profile"][:4] == requested
    assert all(value == requested[-1] for value in problem["expected_profile"][4:])
    for order, value in enumerate(requested, 1):
        assert extremal_block_envelope(requested, order) == value
    exact = exact_obstruction_profile(problem["kernel"], problem["targets"])
    risks = [row["risk"] for row in exact["rows"]]
    assert risks == problem["expected_profile"]


def test_optimalidade_pareada_e_contraexemplo_metrico() -> None:
    for size in range(2, 9):
        example = metric_pair_sharp_example(size)
        assert example["pair"] * 2 == example["bayes"]
        assert example["ratio"] == F(1, 2)
    counterexample = metric_scalar_counterexample()
    assert counterexample["profile"] == [F(0), F(1, 2), F(1, 2), F(1)]
    assert counterexample["profile"][2] < counterexample["scalar_required_order_3"]
    assert counterexample["duality_upper_bound"] < counterexample["global_primal"]


def test_restricao_de_cardinalidade_exata_em_grafos_ponderados() -> None:
    edges = [
        (0, 1, F(3)),
        (0, 2, F(2)),
        (1, 2, F(1)),
        (2, 3, F(4)),
        (3, 4, F(2)),
    ]
    density = weighted_exact_density_profile(5, edges)
    for order in range(2, 6):
        for larger in range(order, 6):
            assert density[order - 1] >= F(order - 1, larger - 1) * density[larger - 1]
            assert density[order - 1] <= F(larger, order) * density[larger - 1]


def test_instabilidade_extrema_da_ordem_critica() -> None:
    for histories in range(3, 9):
        example = critical_order_instability_example(histories, F(1, 1000))
        assert example["total_variation"] == F(1, 1000)
        assert example["concentrated"]["critical_order"] == 2
        assert example["perturbed"]["critical_order"] == histories
        assert example["concentrated"]["global_risk"] == F(1, 2)
        assert example["perturbed"]["global_risk"] == F(1, 2)
        if histories <= 7:
            for key in ("concentrated", "perturbed"):
                exact = exact_obstruction_profile(
                    example[key]["kernel"], example[key]["targets"]
                )
                assert [row["risk"] for row in exact["rows"]] == example[key]["profile"]


def test_compressao_por_um_unico_grafo_pareado() -> None:
    problem = complete_pair_kernel(6)
    result = compress_prior_by_pair_graph(
        problem["kernel"], problem["targets"], [F(1, 6)] * 6
    )
    assert result["bayes_value"] == F(1, 2)
    assert [row["order"] for row in result["chain"]] == [6, 5, 4, 3, 2]
    for row in result["chain"]:
        assert row["actual_bayes"] >= row["graph_bound"] >= row["guarantee"]

    asymmetric_kernel = [
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 3), F(0), F(2, 3)],
        [F(0), F(1, 4), F(3, 4)],
        [F(1, 5), F(2, 5), F(2, 5)],
    ]
    asymmetric = compress_prior_by_pair_graph(
        asymmetric_kernel,
        [F(0), F(1), F(3), F(4)],
        [F(1, 10), F(2, 10), F(3, 10), F(4, 10)],
    )
    assert [row["order"] for row in asymmetric["chain"]] == [4, 3, 2]
    for row in asymmetric["chain"]:
        assert row["actual_bayes"] >= row["graph_bound"] >= row["guarantee"]


def test_ordem_critica_nao_e_monotona_sob_garbling() -> None:
    for histories in range(3, 8):
        example = critical_order_garbling_examples(histories)
        uniform = exact_obstruction_profile(
            example["uniform_kernel"], example["targets"]
        )
        merged = exact_obstruction_profile(
            example["merged_kernel"], example["targets"]
        )
        refined = exact_obstruction_profile(
            example["refined_kernel"], example["targets"]
        )
        assert uniform["critical_order"] == histories
        assert merged["critical_order"] == 2
        assert refined["critical_order"] == 2


def test_estabilidade_direcional_por_deficiencia() -> None:
    source = binary_star_profile([F(1, 2), F(1, 2)])
    target = binary_star_profile([F(3, 5), F(2, 5)])
    identity = [
        [F(1) if left == right else F(0) for right in range(3)]
        for left in range(3)
    ]
    certificate = deficiency_profile_certificate(
        source["kernel"], target["kernel"], identity, source["targets"]
    )
    assert certificate["row_error"] == F(1, 10)
    assert certificate["bound"] == F(1, 10)
    assert certificate["verified"]


def test_np_completude_da_intervencao_privada_reducao() -> None:
    positive = subset_sum_private_intervention_instance([3, 5, 6], 8)
    negative = subset_sum_private_intervention_instance([3, 5, 6], 4)
    assert positive["has_solution"]
    assert not negative["has_solution"]
    assert {
        row["subset"] for row in positive["subsets"] if row["feasible"]
    } == {(0, 1)}
    for row in positive["subsets"]:
        retained = [
            F(0) if index in row["subset"] else weight
            for index, weight in enumerate(positive["weights"])
        ]
        assert binary_star_profile(retained)["global_risk"] == row["residual_risk"]


def test_caracterizacao_exata_da_fusao_de_colunas() -> None:
    proportional_kernel = [
        [F(1, 4), F(1, 4), F(1, 2)],
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 4), F(1, 4), F(1, 2)],
    ]
    proportional = bayes_preserving_fusion_characterization(
        proportional_kernel, [F(0), F(1), F(2)], 0, 1
    )
    assert proportional["preserves_all_bayes_values"]
    assert proportional["proportional"]

    same_target_kernel = [
        [F(1, 4), F(1, 4), F(1, 2)],
        [F(1, 2), F(1, 4), F(1, 4)],
        [F(0), F(0), F(1)],
    ]
    same_target = bayes_preserving_fusion_characterization(
        same_target_kernel, [F(0), F(0), F(1)], 0, 1
    )
    assert same_target["preserves_all_bayes_values"]
    assert same_target["same_nonambiguous_target"]

    destructive_kernel = [
        [F(1, 2), F(0), F(1, 2)],
        [F(0), F(0), F(1)],
        [F(0), F(1, 2), F(1, 2)],
    ]
    destructive = bayes_preserving_fusion_characterization(
        destructive_kernel, [F(0), F(0), F(1)], 0, 1
    )
    assert not destructive["preserves_all_bayes_values"]
    destructive_prior = [F(1, 2), F(0), F(1, 2)]
    assert dual_bayes_certificate(
        destructive_kernel, [F(0), F(0), F(1)], destructive_prior
    )["value"] < dual_bayes_certificate(
        destructive["merged_kernel"], [F(0), F(0), F(1)], destructive_prior
    )["value"]

    for kernel, targets, result in (
        (proportional_kernel, [F(0), F(1), F(2)], proportional),
        (same_target_kernel, [F(0), F(0), F(1)], same_target),
    ):
        for numerator in range(1, 6):
            prior = [F(numerator, 7), F(6 - numerator, 7), F(1, 7)]
            before = dual_bayes_certificate(kernel, targets, prior)["value"]
            after = dual_bayes_certificate(
                result["merged_kernel"], targets, prior
            )["value"]
            assert before == after


def test_realizabilidade_exata_para_tres_historicos() -> None:
    for pair_value, global_value in (
        (F(0), F(0)),
        (F(1), F(1)),
        (F(1), F(3, 2)),
        (F(1), F(2)),
    ):
        problem = exact_three_history_profile_kernel(pair_value, global_value)
        exact = exact_obstruction_profile(problem["kernel"], problem["targets"])
        assert [row["risk"] for row in exact["rows"]] == [
            F(0), pair_value, global_value
        ]


def test_cota_adaptativa_por_posto_local_e_rigidez() -> None:
    contributions = [(1, F(3, 5)), (2, F(3, 10)), (5, F(1, 10))]
    adaptive = local_rank_profile_bound(7, 15, contributions)
    ambient = vector_profile_coefficient(7, 15, 5)
    assert adaptive == F(1536, 5005)
    assert ambient == F(3, 1001)
    assert adaptive > ambient

    rigid = extremal_support_rigidity_certificate(
        4, 8, 2, [(3, F(2, 5)), (3, F(3, 5))]
    )
    assert not rigid["strict"]
    assert rigid["all_positive_components_full_support"]
    nonrigid = extremal_support_rigidity_certificate(
        4, 8, 2, [(2, F(1, 5)), (3, F(4, 5))]
    )
    assert nonrigid["strict"]
    assert not nonrigid["all_positive_components_full_support"]


def test_representacao_hipergrafica_ponderada() -> None:
    hyperedges = [
        (vertices, F(2)) for vertices in combinations(range(5), 3)
    ]
    profile = weighted_hypergraph_density_profile([F(1)] * 5, hyperedges)
    assert profile == [
        F(0),
        F(0),
        F(2, 3),
        F(2),
        F(4),
    ]


def test_envelope_grafico_universal_escalar() -> None:
    kernel = [
        [F(1, 2), F(1, 2), F(0), F(0)],
        [F(1, 2), F(0), F(1, 2), F(0)],
        [F(0), F(1, 3), F(1, 3), F(1, 3)],
        [F(0), F(0), F(1, 2), F(1, 2)],
    ]
    result = scalar_profile_graph_envelope(
        kernel, [F(0), F(1), F(3), F(4)]
    )
    assert result["verified"]
    assert result["envelope_profile"] == result["target_profile"]
    assert len(result["graphs"]) == 3


def test_realizabilidade_vetorial_ampliada_e_dimensao_minima() -> None:
    examples = {
        (F(0), F(1), F(2), F(3)): 1,
        (F(0), F(0), F(1), F(3)): 2,
        (F(0), F(1), F(3), F(4)): 2,
        (F(0), F(0), F(0), F(1)): 3,
        (F(0), F(1), F(1), F(1)): 1,
    }
    for profile, expected_dimension in examples.items():
        assert minimum_enlarged_action_dimension(profile) == expected_dimension
        assert vector_extended_profile_is_admissible(profile, expected_dimension)
        for order, expected in enumerate(profile, 1):
            assert vector_extremal_block_envelope(
                profile, expected_dimension, order
            ) == expected


def test_realizacao_ponderada_com_cinco_historicos() -> None:
    problem = five_history_weighted_profile()
    assert weighted_vertex_density_profile(
        problem["vertex_weights"], problem["edges"]
    ) == problem["expected_profile"]
    exact = exact_obstruction_profile(problem["kernel"], problem["targets"])
    assert [row["risk"] for row in exact["rows"]] == problem["expected_profile"]
    assert len(problem["outputs"]) == 15
