#!/usr/bin/env python3
"""Auditoria cruzada entre resultados exatos e afirmações dos preprints."""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction as F
from pathlib import Path
import re
from typing import Any


ROOT = Path(__file__).resolve().parent
REPOSITORY = ROOT.parent
RESULTS = ROOT / "results"
PT = REPOSITORY / "Perfis_de_Obstrucoes_Minimax_como_Instrumentos_de_Otimizacao_Certificada_de_Representacoes.md"
EN = REPOSITORY / "Minimax_Obstruction_Profiles_for_Certified_Representation_Optimization.md"
THEORY_PT = REPOSITORY / "Perfis_de_Obstrucoes_Minimax_em_Kernels_Estocasticos_Finitos.md"
OPTIMIZATION_PT = REPOSITORY / "Otimizacao_de_Representacoes_Orientada_por_Certificados_de_Recuperabilidade.md"
SOLVER_AUDIT_RESULTS = REPOSITORY / "pom_clinical_audit" / "results"


def read_json(name: str) -> dict[str, Any]:
    return json.loads((RESULTS / name).read_text(encoding="utf-8"))


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(text: str, snippet: str, label: str) -> None:
    if snippet not in text and " ".join(snippet.split()) not in " ".join(text.split()):
        raise AssertionError(f"{label}: trecho ausente: {snippet!r}")


def audit_core() -> dict[str, Any]:
    core = read_json("core_certificates.json")
    diagnostic = core["diagnostic_h1"]
    a = diagnostic["representation_a"]
    b = diagnostic["representation_b"]
    assert a["certificate"]["gap"] == "0"
    assert b["certificate"]["gap"] == "0"
    assert a["profile"]["risks"] == ["0", "1/3", "1/3"]
    assert b["profile"]["risks"] == ["0", "1/4", "1/3"]
    assert a["profile"]["critical_order"] == 2
    assert b["profile"]["critical_order"] == 3
    assert b["collective_excess"] == "1/12"
    uniform = core["uniform_star_theorem"]
    assert uniform["formula"] == "O_k=(k-1)/(n+k-2)"
    assert uniform["domain"] == "n>=2, 1<=k<=n"
    cases = uniform["cases"]
    assert [case["histories"] for case in cases] == list(range(2, 9))
    for case in cases:
        histories = case["histories"]
        expected = [
            str(F(order - 1, histories + order - 2))
            for order in range(1, histories + 1)
        ]
        assert case["closed_profile"] == expected
        assert case["enumerated_profile"] == expected
        assert case["pairwise_risk"] == str(F(1, histories))
        assert case["global_risk"] == "1/2"
        assert case["critical_order"] == histories
        certificates = case["witness_certificates"]
        assert len(certificates) == histories
        for order, certificate in enumerate(certificates, 1):
            assert certificate["order"] == order
            assert certificate["risk"] == expected[order - 1]
            assert certificate["certificate"]["gap"] == "0"
            assert certificate["certificate"]["optimal"] is True
    h3 = core["constructive_h3"]
    assert h3["budget_certificate"]["post_intervention_lower_bound"] == "1/6"
    assert h3["preservation_certificate"]["modified_dual_lower_bound"] == "1/4"
    return {
        "profile_a": a["profile"]["risks"],
        "profile_b": b["profile"]["risks"],
        "uniform_star_n8_profile": cases[-1]["closed_profile"],
        "uniform_star_critical_order_n8": 8,
        "h3_coarse_bound": "1/6",
        "h3_refined_bound": "1/4",
    }


def audit_structural() -> dict[str, Any]:
    payload = read_json("structural_certificates.json")
    assert payload["status"] == "structural_certificates_complete"

    universal = payload["universal_bound"]
    assert universal["formula"] == "O_k >= ((k-1)/(ell-1)) O_ell"
    assert universal["domain"] == "2<=k<=ell<=n"
    assert universal["pairwise_corollary"] == "S <= (n-1) O_2"
    assert universal["collective_excess_corollary"] == (
        "Delta_2 <= ((n-2)/(n-1)) S"
    )
    examples = universal["exact_examples"]
    assert {row["name"] for row in examples} == {
        "complete_six",
        "triangle_with_tail",
        "path_five",
    }
    assert sum(row["inequalities_checked"] for row in examples) == 35
    for row in examples:
        assert row["critical_order"] <= row["helly_bound"]

    sharp = payload["sharpness_construction"]
    assert sharp["formula"] == "O_k=(k-1)/(2(n-1))"
    assert sharp["global_risk"] == "1/2"
    assert sharp["all_subfamily_certificates_checked"] == 501
    cases = sharp["cases"]
    assert [case["histories"] for case in cases] == list(range(2, 9))
    for case in cases:
        histories = case["histories"]
        expected = [
            str(F(order - 1, 2 * (histories - 1)))
            for order in range(1, histories + 1)
        ]
        assert case["profile"] == expected
        assert case["global_risk"] == "1/2"
        assert case["critical_order"] == histories
        assert len(case["canonical_certificates"]) == histories
        assert all(
            certificate["gap"] == "0"
            for certificate in case["canonical_certificates"]
        )
    assert cases[-1]["profile"] == [
        "0",
        "1/14",
        "1/7",
        "3/14",
        "2/7",
        "5/14",
        "3/7",
        "1/2",
    ]

    convex = payload["convex_loss_extension"]
    assert convex["scalar_bound"] == "O_k >= ((k-1)/(ell-1)) O_ell"
    assert convex["power_profile"] == "O_k=(k-1)/(2^p(n-1))"
    assert convex["integer_powers_checked"] == [1, 2, 3]
    assert convex["all_power_subfamily_certificates_checked"] == 1503
    assert convex["vector_bound"] == "O_k >= C(k-1,d)/C(ell-1,d) O_ell"
    assert convex["vector_sharpness_status"] == (
        "established_by_complete_weighted_hypergraphs"
    )
    assert len(convex["power_cases"]) == 3
    for power_case in convex["power_cases"]:
        power = power_case["power"]
        assert [case["histories"] for case in power_case["cases"]] == list(
            range(2, 9)
        )
        for case in power_case["cases"]:
            histories = case["histories"]
            expected = [
                str(F(order - 1, (2**power) * (histories - 1)))
                for order in range(1, histories + 1)
            ]
            assert case["profile"] == expected
            assert case["critical_order"] == histories
            assert all(
                certificate["gap"] == "0"
                for certificate in case["canonical_certificates"]
            )
    dimensions = convex["vector_coefficients"]
    assert [row["action_dimension"] for row in dimensions] == [1, 2, 3, 4]
    assert all(row["larger_order"] == 16 for row in dimensions)

    extensions = payload["consolidated_extensions"]
    local = extensions["local_rank_bound"]
    assert F(local["ambient_bound"]) == F(3, 1001)
    assert F(local["adaptive_bound"]) == F(1536, 5005)
    assert F(local["adaptive_bound"]) > F(local["ambient_bound"])
    hypergraph = extensions["weighted_uniform_hypergraph"]
    assert hypergraph["profile"] == ["0", "0", "2/3", "2", "4"]
    envelope = extensions["scalar_graph_envelope"]
    assert envelope["target_profile"] == envelope["envelope_profile"]
    assert len(envelope["graphs"]) == 3
    dimension_rows = extensions["vector_enlarged_realizability"]
    assert [row["minimum_enlarged_dimension"] for row in dimension_rows] == [
        1, 2, 2, 3, 1
    ]
    assert all(row["profile"] == row["block_envelope"] for row in dimension_rows)
    five = extensions["five_history_realization"]
    assert five["profile"] == ["0", "1", "2", "2", "8/3"]
    assert five["outputs"] == 15
    rigidity = extensions["equality_rigidity"]
    assert rigidity["full_support_only"]["strict"] is False
    assert rigidity["full_support_only"]["all_positive_components_full_support"]
    assert rigidity["lower_support_strict_improvement"]["strict"] is True

    reduction = payload["clique_reduction"]
    assert reduction["graphs"] == 64
    assert reduction["orders_per_graph"] == 3
    assert reduction["milp_decisions_checked"] == 192
    assert reduction["threshold_equivalence_failures"] == 0
    assert reduction["maximum_numerical_overshoot"] < 1e-8
    assert payload["milp"]["variables"] == "2n+|V|"
    assert payload["milp"]["binary_selectors"] == "n"

    transfer = payload["transfer_stability"]
    assert transfer["bound_verified"] is True
    assert F(transfer["original_value"]) == F(1, 3)
    assert F(transfer["modified_value"]) == F(6, 25)
    assert F(transfer["absolute_difference"]) == F(7, 75)
    assert F(transfer["epsilon"]) == F(1, 6)
    assert F(transfer["absolute_difference"]) <= F(transfer["epsilon"])

    return {
        "subfamily_certificates": 501,
        "power_subfamily_certificates": 1503,
        "clique_milp_decisions": 192,
        "n8_extremal_profile": cases[-1]["profile"],
        "local_rank_adaptive_bound": local["adaptive_bound"],
        "five_history_profile": five["profile"],
        "scalar_envelope_graphs": len(envelope["graphs"]),
        "minimum_enlarged_dimensions": [
            row["minimum_enlarged_dimension"] for row in dimension_rows
        ],
        "transfer_epsilon": transfer["epsilon"],
    }


def audit_lean() -> dict[str, Any]:
    report = read_json("lean_verification.json")
    assert report["status"] == "lean_verification_passed"
    expected_declarations = 402
    assert report["declaration_count"] == expected_declarations
    assert report["sorry_ax_present"] is False
    assert report["source_snapshot"] == "temporary_source_only_copy"
    assert report["source_snapshot_hashes_match"] is True
    assert report["source_manifest_complete"] is True
    assert report["project_build_in_lean_path"] is False
    assert report["foreign_project_artifacts_in_dependency_paths"] == []
    assert report["temporary_project_olean_only"] is True
    allowed = {"Classical.choice", "Quot.sound", "propext"}
    assert set(report["allowed_axioms"]) == allowed
    assert set(report["used_axioms"]) <= allowed
    declarations = report["declarations"]
    assert len(declarations) == expected_declarations
    assert len({entry["name"] for entry in declarations}) == expected_declarations
    names = {entry["name"] for entry in declarations}
    assert "PerfisMinimax.uniformStarRatio_eq_card" in names
    assert "PerfisMinimax.uniformStarProfile_eq" in names
    assert "PerfisMinimax.prior_compression_step" in names
    assert "PerfisMinimax.metricPairValue_le_actionLoss" in names
    assert "PerfisMinimax.privateBenefit_not_submodular" in names
    assert "PerfisMinimax.commonMinimizer_decomposition" in names
    assert "PerfisMinimax.localCoefficient_refines_ambient" in names
    assert "PerfisMinimax.rigidity_of_sharp_weighted_bound" in names
    assert "PerfisMinimax.normalized_ratio_iff" in names
    assert "PerfisMinimax.finiteEnvelope_exact" in names
    assert "PerfisMinimax.fiveHistory_density_table" in names
    assert "PerfisMinimax.lagrangeVectorMinimax_exact" in names
    assert "PerfisMinimax.lagrangeVectorSubfamilyMinimax_exact" in names
    assert "PerfisMinimax.vectorExtremalBlockRealizable_iff_expandedVectorProfile" in names
    assert "PerfisMinimax.kernelProfileUpTo_garbling_monotone" in names
    assert "PerfisMinimax.targetSeparatedFusion_iff_proportional_or_sameTarget" in names
    assert "PerfisMinimax.residualInterventionDecision_iff_vertexCoverDecision" in names
    assert "PerfisMinimax.globalBilateralGap_approximation" in names
    assert "PerfisMinimax.chooseMinUpper_exact_optimal" in names
    assert "PerfisMinimax.bounded_support_decomposition_order_law" in names
    assert "PerfisMinimax.universal_convex_dimension_order_law" in names
    assert "PerfisMinimax.encodedResidualVerifier_eq_true" in names
    assert "PerfisMinimax.residual_npComplete_of_vertexCover_npComplete" in names
    assert "PerfisMinimax.residual_stronglyNPComplete_of_vertexCover_stronglyNPComplete" in names
    assert "PerfisMinimax.rationalCertificateChecker_sound" in names
    assert "PerfisMinimax.certifiedSchedulerChoice_sound" in names
    assert "PerfisMinimax.publishedReplay_minimax_exact" in names
    assert "PerfisMinimax.empiricalCountKernel_isStochastic" in names
    assert "PerfisMinimax.publishedEmpiricalDistribution_normalized" in names
    assert "PerfisMinimax.publishedCollectiveExcess_positive" in names
    compiled = report["temporary_compiled_artifacts"]
    assert report["temporary_compiled_artifact_count"] == len(compiled) == 41
    assert len({entry["module"] for entry in compiled}) == len(compiled)
    source_hashes = {
        str(Path(source["path"]).relative_to("teoria/lean")): source["sha256"]
        for source in report["sources"]
        if source["path"].endswith(".lean")
    }
    assert {entry["module"] for entry in compiled} == set(source_hashes)
    for entry in compiled:
        assert entry["source_sha256"] == source_hashes[entry["module"]]
        assert len(entry["olean_sha256"]) == 64
    for source in report["sources"]:
        path = REPOSITORY / source["path"]
        assert path.is_file()
        assert path.stat().st_size == source["bytes"]
        assert sha256(path) == source["sha256"]
    return {
        "declarations": expected_declarations,
        "used_axioms": sorted(report["used_axioms"]),
        "toolchain": report["toolchain"],
    }


def audit_rational_solver() -> dict[str, Any]:
    baseline = json.loads(
        (
            SOLVER_AUDIT_RESULTS
            / "randomized_kernel_solver_baseline_frozen.json"
        ).read_text(encoding="utf-8")
    )
    assert baseline["solver_mode"] == "frozen"
    assert baseline["seed"] == 20261210
    assert baseline["cases"] == 160
    assert baseline["histories_range"] == [2, 10]
    assert baseline["outputs_range"] == [2, 10]
    assert baseline["exact_certificates"] == 150
    assert baseline["positive_gap_certificates"] == 10
    assert baseline["all_certificates_exact"] is False
    assert len(baseline["problematic_cases"]) == 10
    assert baseline["largest_gap_float"] > 0
    assert all(F(case["gap"]) > 0 for case in baseline["problematic_cases"])
    specifications = (
        ("randomized_kernel_solver_audit.json", 20261210, 160, 10, 10),
        ("randomized_kernel_solver_stress_1000.json", 20261212, 1000, 10, 10),
        ("randomized_kernel_solver_stress_500_12x12.json", 20261213, 500, 12, 12),
    )
    method_totals: dict[str, int] = {}
    total = 0
    for name, seed, cases, histories, outputs in specifications:
        payload = json.loads(
            (SOLVER_AUDIT_RESULTS / name).read_text(encoding="utf-8")
        )
        assert payload["seed"] == seed
        assert payload["solver_mode"] == "exact"
        assert payload["cases"] == cases
        assert payload["histories_range"] == [2, histories]
        assert payload["outputs_range"] == [2, outputs]
        assert payload["exact_certificates"] == cases
        assert payload["positive_gap_certificates"] == 0
        assert payload["all_certificates_exact"] is True
        assert payload["largest_gap"] == "0"
        assert payload["largest_gap_float"] == 0.0
        assert payload["problematic_cases"] == []
        assert sum(payload["methods"].values()) == cases
        for method, count in payload["methods"].items():
            method_totals[method] = method_totals.get(method, 0) + count
        total += cases
    assert method_totals.get("active_exact_primal_dual_vertex", 0) > 0
    return {
        "frozen_baseline": {
            "audited_cases": 160,
            "exact_certificates": 150,
            "positive_gaps": 10,
            "largest_gap": baseline["largest_gap"],
            "largest_gap_float": baseline["largest_gap_float"],
        },
        "audited_cases": total,
        "exact_certificates": total,
        "positive_gaps": 0,
        "joint_vertex_reconstructions": method_totals[
            "active_exact_primal_dual_vertex"
        ],
        "method_totals": dict(sorted(method_totals.items())),
    }


def audit_provenance() -> dict[str, Any]:
    checked = 0

    for name in ("core_manifest.json", "synthetic_manifest.json"):
        manifest = read_json(name)
        result = ROOT / manifest["result"]
        script = ROOT / manifest["script"]
        assert sha256(result) == manifest["result_sha256"]
        assert sha256(script) == manifest["script_sha256"]
        checked += 2

    exploratory = read_json("vitaldb_exploratory_manifest.json")
    assert exploratory["status"] == "exploratory_artifacts_hashed"
    for relative, expected in exploratory["files_sha256"].items():
        assert sha256(ROOT / relative) == expected
        checked += 1
    for group in ("code_sha256", "source_metadata_sha256"):
        for relative, expected in exploratory[group].items():
            assert sha256(REPOSITORY / relative) == expected
            checked += 1
    catalog = read_json("vitaldb_exhaustive_catalog.json")
    assert exploratory["catalog_code_fingerprint"] == catalog["code_fingerprint"]

    constructive = read_json("vitaldb_constructive_search_manifest.json")
    assert constructive["status"] == "constructive_search_artifacts_hashed"
    for relative, expected in constructive["files_sha256"].items():
        assert sha256(ROOT / relative) == expected
        checked += 1
    assert constructive["fixed_constants"] == {
        "maximum_global_evaluations": 20,
        "start": "1-1-1-1-1-1-1-1",
        "trials": 1000,
    }

    structural = read_json("structural_manifest.json")
    assert structural["status"] == "structural_artifacts_hashed"
    for relative, expected in structural["files_sha256"].items():
        assert sha256(ROOT / relative) == expected
        checked += 1

    external = read_json("external_benchmark_manifest.json")
    assert external["status"] == "external_benchmark_artifacts_hashed"
    assert sha256(ROOT / external["result"]) == external["result_sha256"]
    checked += 1
    for relative, expected in external["code_sha256"].items():
        assert sha256(REPOSITORY / relative) == expected
        checked += 1
    return {"hashed_artifacts_checked": checked, "manifests": 6}


def audit_synthetic() -> dict[str, Any]:
    payload = read_json("synthetic_screening.json")
    catalog = payload["catalog"]
    assert catalog["candidates"] == 1820
    assert catalog["strictly_better_candidates"] == 126
    expected = {
        "no_screening": 0,
        "one_global_prior": 395,
        "threshold_order_2": 834,
        "six_sparse_priors": 983,
        "six_global_priors": 1245,
        "combined_12_priors": 1291,
        "threshold_order_3": 1595,
        "closed_form_specialized": 1694,
    }
    for name, eliminated in expected.items():
        result = payload["results"][name]
        assert result["eliminated"] == eliminated
        assert result["false_eliminations"] == 0
        assert result["better_candidates_preserved"] == 126
    rows = payload["candidate_audit"]
    assert len(rows) == 1820
    assert sum(row["strictly_better_than_incumbent"] for row in rows) == 126
    for name, eliminated in expected.items():
        if name == "no_screening":
            continue
        discarded = [row for row in rows if name in row["discarded_by"]]
        assert len(discarded) == eliminated
        assert not any(row["strictly_better_than_incumbent"] for row in discarded)
    assert round(float(100 * F(payload["results"]["threshold_order_2"]["elimination_fraction"])), 1) == 45.8
    assert round(float(100 * F(payload["results"]["threshold_order_3"]["elimination_fraction"])), 1) == 87.6
    assert round(float(100 * F(payload["results"]["closed_form_specialized"]["elimination_fraction"])), 1) == 93.1
    assert (
        payload["results"]["closed_form_specialized"]["median_elapsed_ns"]
        < payload["results"]["threshold_order_2"]["median_elapsed_ns"]
    )
    assert (
        payload["results"]["closed_form_specialized"]["median_elapsed_ns"]
        < payload["results"]["threshold_order_3"]["median_elapsed_ns"]
    )
    return {
        "candidates": 1820,
        "better": 126,
        "eliminations": expected,
    }


def audit_vitaldb() -> dict[str, Any]:
    profiles = read_json("vitaldb_selected_profiles.json")
    expected_profiles = {
        "uniform": (0, {"2": 39}),
        "guided": (4, {"2": 35, "3": 4}),
        "random_baseline": (2, {"2": 37, "3": 2}),
    }
    for name, (positive, orders) in expected_profiles.items():
        summary = profiles["representations"][name]["summary"]
        assert summary["collective_excess_positive_blocks"] == positive
        assert summary["critical_order_counts"] == orders

    catalog = read_json("vitaldb_exhaustive_catalog.json")
    assert catalog["allocations"] == 1107
    assert catalog["blocks_per_allocation"] == 39
    assert catalog["certified_block_problems"] == 43173
    assert catalog["joint_vertex_repairs"] == 11
    assert catalog["allocations_requiring_joint_vertex_repair"] == 11
    assert sum(catalog["solver_method_counts"].values()) == 43173
    assert catalog["best"]["allocation"] == [2, 2, 0, 0, 0, 2, 0, 2]
    assert catalog["best"]["mean_risk"] == (
        "313994738383405436411/151150924990095750720"
    )
    risks = [F(row["mean_risk"]) for row in catalog["entries"]]
    assert risks.count(min(risks)) == 1

    screening = read_json("vitaldb_screening.json")
    assert F(screening["incumbent"]["mean_risk"]) == F(
        "64358694282153723694/29245964830933650345"
    )
    expected_screening = {
        "one_global": (62, 1045),
        "global_bank": (899, 208),
        "pair_witness_bank": (901, 206),
        "order_three_witness_bank": (908, 199),
        "combined_bank": (910, 197),
    }
    candidate_rows = screening["candidate_audit"]
    assert len(candidate_rows) == 1107
    assert sum(row["strictly_better_than_incumbent"] for row in candidate_rows) == 64
    for name, (eliminated, remaining) in expected_screening.items():
        result = screening["methods"][name]
        assert result["eliminated"] == eliminated
        assert result["remaining"] == remaining
        assert result["false_eliminations"] == 0
        assert result["better_than_incumbent_preserved"] == 64
        assert result["best_survivor"] == [2, 2, 0, 0, 0, 2, 0, 2]
        discarded = [row for row in candidate_rows if name in row["discarded_by"]]
        assert len(discarded) == eliminated
        assert not any(row["strictly_better_than_incumbent"] for row in discarded)
        for row in candidate_rows:
            assert F(row["exact_mean_risk"]) >= F(
                row["mean_lower_bounds"][name]
            )
        for row in discarded:
            assert F(row["mean_lower_bounds"][name]) >= F(
                screening["incumbent"]["mean_risk"]
            )
    assert round(100 * screening["methods"]["global_bank"]["time_saved_fraction"], 1) == 43.5
    assert round(100 * screening["methods"]["pair_witness_bank"]["time_saved_fraction"], 1) == 30.4
    assert round(100 * screening["methods"]["order_three_witness_bank"]["time_saved_fraction"], 1) == 30.2
    assert round(100 * screening["methods"]["combined_bank"]["time_saved_fraction"], 1) == 29.5
    assert round(100 * screening["methods"]["one_global"]["time_saved_fraction"], 1) == -22.9
    assert round(screening["exhaustive_serial_equivalent_seconds"], 1) == 417.5
    assert round(screening["methods"]["global_bank"]["serial_equivalent_total_seconds"], 1) == 236.0

    constructive = read_json("vitaldb_constructive_search.json")
    witness = constructive["witness_ordered"]
    random = constructive["random_ordered"]
    assert witness["evaluations"] == 19
    assert witness["best"] == [0, 2, 0, 0, 2, 2, 2, 0]
    assert witness["best_risk"] == "25879818139072949543/12421066144411975050"
    assert not witness["reached_global_best"]
    assert random["trials"] == 1000
    assert random["trials_better_than_witness"] == 25
    assert random["trials_equal_to_witness"] == 22
    assert random["trials_reaching_global_best"] == 25
    trials = constructive["random_trial_results"]
    assert len(trials) == 1000
    assert [trial["seed"] for trial in trials] == list(range(1000))
    assert all(0 < trial["evaluations"] <= random["budget_per_trial"] for trial in trials)
    witness_risk = F(witness["best_risk"])
    assert sum(F(trial["best_risk"]) < witness_risk for trial in trials) == 25
    assert sum(F(trial["best_risk"]) == witness_risk for trial in trials) == 22
    assert sum(trial["reached_global_best"] for trial in trials) == 25
    return {
        "allocations": 1107,
        "certified_problems": 43173,
        "joint_repairs": 11,
        "best_allocation": catalog["best"]["allocation"],
        "screening": expected_screening,
        "constructive_evaluations": 19,
    }


def audit_external_benchmark() -> dict[str, Any]:
    payload = read_json("external_benchmark.json")
    assert payload["status"] == "external_benchmark_complete"
    assert payload["classification"] == "exploratory_external_domain_benchmark"
    protocol = payload["protocol"]
    assert protocol == {
        "datasets": 3,
        "representations_per_dataset": 48,
        "representations_total": 144,
        "outputs": 16,
        "stochastic_phases": 8,
        "initial_bank_size": 5,
        "timing_repeats": 3,
        "loss": "absolute",
        "kernel_construction_timed": False,
        "kernel_construction_reason": (
            "identical precomputed kernels are consumed by both strategies"
        ),
        "target_blind_representation_construction": True,
        "discard_rule": "exact_fraction_bank_lower_bound >= incumbent_upper",
    }
    expected = {
        "synthetic": (128, 2, 46, 11),
        "diabetes": (192, 0, 48, 1),
        "digits": (256, 0, 48, 43),
    }
    results: dict[str, Any] = {}
    for dataset in payload["datasets"]:
        name = dataset["name"]
        histories, eliminated, solved, exact = expected[name]
        assert dataset["histories"] == histories
        assert dataset["representations"] == 48
        assert dataset["outputs"] == 16
        assert dataset["stochastic_phases"] == 8
        assert dataset["bank_size"] == 5
        assert dataset["eliminated"] == eliminated
        assert dataset["solved_globally"] == solved
        assert dataset["false_discards"] == 0
        assert dataset["best_upper_preserved"] is True
        assert dataset["exact_candidate_certificates"] == exact
        assert len(dataset["candidate_intervals"]) == 48
        assert len(dataset["baseline_timing_ns"]) == 3
        assert len(dataset["screening_timing_ns"]) == 3
        assert dataset["baseline_median_ns"] > 0
        assert dataset["screening_median_ns"] > dataset["baseline_median_ns"]
        assert dataset["time_saved_fraction"] < 0
        lower = F(dataset["catalog_lower"])
        upper = F(dataset["catalog_upper"])
        gap = F(dataset["catalog_gap"])
        assert lower <= upper
        assert upper - lower == gap
        assert float(gap) < 1.2e-13
        discarded_rows = [
            row for row in dataset["candidate_intervals"] if row["discarded"]
        ]
        assert len(discarded_rows) == eliminated
        for row in dataset["candidate_intervals"]:
            row_lower = F(row["lower"])
            row_upper = F(row["upper"])
            assert row_lower <= row_upper
            assert row_upper - row_lower == F(row["gap"])
            if row["discarded"]:
                assert row["bank_lower_bound"] is not None
                assert F(row["bank_lower_bound"]) >= upper
        results[name] = {
            "histories": histories,
            "eliminated": eliminated,
            "baseline_seconds": dataset["baseline_median_ns"] / 1e9,
            "screening_seconds": dataset["screening_median_ns"] / 1e9,
            "time_change_percent": -100 * dataset["time_saved_fraction"],
            "catalog_gap": dataset["catalog_gap"],
        }

    summary = payload["summary"]
    assert summary == {
        "histories_total": 576,
        "representations_total": 144,
        "eliminated_total": 2,
        "false_discards_total": 0,
        "all_best_upper_bounds_preserved": True,
    }
    return results


def audit_articles() -> dict[str, Any]:
    pt = PT.read_text(encoding="utf-8")
    en = EN.read_text(encoding="utf-8")
    external = read_json("external_benchmark.json")
    for text, label in ((pt, "pt"), (en, "en")):
        for forbidden in ("EMAR-SB", "TORM"):
            if forbidden in text:
                raise AssertionError(f"{label}: nome legado presente: {forbidden}")
        expected_tags = 40 if label == "pt" else 28
        assert text.count("\\tag{") == expected_tags
        require(text, "43.173" if label == "pt" else "43,173", label)
        require(text, "1.107" if label == "pt" else "1,107", label)
        require(text, "1.820" if label == "pt" else "1,820", label)
        require(text, "1/12", label)
        require(text, "43,5%" if label == "pt" else "43.5%", label)
        require(text, "30,4%" if label == "pt" else "30.4%", label)
        require(text, "30,2%" if label == "pt" else "30.2%", label)
        require(text, "29,5%" if label == "pt" else "29.5%", label)
        require(text, "25", label)
        require(text, "22", label)
        require(text, r"\mathfrak O_k(U_n)=\frac{k-1}{n+k-2}", label)
        require(text, r"\frac{k-1}{\ell-1}\mathfrak O_\ell(R)", label)
        require(text, "1/14", label)
        structural_snippets = (
            (
                "Teorema 4A (construção inversa por blocos extremais)",
                "Teorema 4B (caracterização necessária e suficiente)",
                "Teorema 5A (decomposição balanceada do valor de Bayes)",
                "Corolário 1C (cota adaptativa pelo posto local)",
                "Teorema 6B (optimalidade da constante métrica pareada)",
                "Teorema 6C (contraexemplo à extensão escalar irrestrita)",
                "Teorema 7A (representação hipergáfica ponderada)",
                "Teorema 7B (realizabilidade convexa vetorial ampliada)",
                "Corolário 1D (dimensão convexa mínima ampliada)",
                "Teorema 7C (rigidez necessária da igualdade vetorial)",
                "Teorema 8A (restrição de cardinalidade exata em grafos ponderados)",
                "Teorema 8B (envelope gráfico universal do perfil escalar)",
                "Teorema 8C (realização ponderada com cinco históricos)",
                "Proposição 1A (compressão por um único grafo pareado)",
                "Teorema 4C (realizabilidade exata para três históricos)",
                "Proposição 4B (caracterização da fusão que preserva todo valor de Bayes)",
                "Teorema 10A (não monotonicidade da ordem crítica exata)",
                "Teorema 12A (instabilidade extrema da ordem crítica)",
                "Teorema 12B (estabilidade por deficiência direcional)",
                "Teorema 13A (NP-completude da intervenção privada ideal)",
            )
            if label == "pt"
            else (
                "Theorem 4A (inverse construction by extremal blocks)",
                "Theorem 4B (necessary and sufficient characterization)",
                "Theorem 5A (balanced decomposition of Bayes value)",
                "Corollary 1B (local-rank adaptive bound)",
                "Theorem 6A (weighted hypergraph representation and vector sharpness)",
                "Theorem 6B (enlarged vector realizability)",
                "Corollary 1C (minimum enlarged convex dimension)",
                "Theorem 6C (support rigidity at equality)",
                "Theorem 6D (sharp paired metric constant)",
                "Theorem 6E (counterexample to an unrestricted scalar extension)",
                "Theorem 7A (fixed-cardinality restriction for weighted graphs)",
                "Theorem 7B (universal graph envelope for scalar profiles)",
                "Theorem 7C (a weighted five-history realization)",
                "Corollary 1A (compression through one paired graph)",
                "Theorem 4C (exact realizability for three histories)",
                "Proposition 4A (complete characterization of universally safe column fusion)",
                "Theorem 8B (critical order is not monotone under garbling)",
                "Theorem 8C (extreme instability of exact critical order)",
                "Theorem 8D (stability through directional deficiency)",
                "Theorem 9A (NP-completeness of ideal private intervention)",
            )
        )
        for snippet in structural_snippets:
            require(text, snippet, label)
        require(text, "2n+|V|", label)
        require(
            text,
            r"\kappa(R)\le\min(n,d_{\mathrm{ef}}+1)"
            if label == "pt"
            else r"\kappa(R)\le\min(n,d_{\mathrm{eff}}+1)",
            label,
        )
        require(text, r"\operatorname{TV}", label)
        require(text, r"\frac{\binom{k-1}{r}}{\binom{m-1}{r}}", label)
        require(text, "3/1001", label)
        require(text, "1536/5005", label)
        require(text, "1.503" if label == "pt" else "1,503", label)
        require(text, "144", label)
        require(text, "256", label)
        require(text, "173,5%" if label == "pt" else "173.5%", label)
        require(text, "182,1%" if label == "pt" else "182.1%", label)
        require(
            text,
            "apenas duas soluções" if label == "pt" else "only two full solves",
            label,
        )
        require(
            text,
            "resolve a optimalidade da constante"
            if label == "pt"
            else "sharpness is established in the general convex class",
            label,
        )
        require(
            text,
            "pode descartar empates" if label == "pt" else "may discard ties",
            label,
        )
        require(
            text,
            "337 declarações públicas" if label == "pt" else "337 distinct public declarations",
            label,
        )
        if label == "pt":
            require(text, "W[1]-difícil", label)
            require(text, "Comparador especializado", label)
            require(text, "1.694", label)
            require(text, "digest canônico", label)
            require(text, "143 certificados", label)
            require(text, "17 certificados", label)
            require(text, "1.000 de 1.000", label)
            require(text, "500 de 500", label)
            require(text, "150 de 160", label)
            require(text, "10 gaps positivos", label)
        require(
            text,
            "NP-completo" if label == "pt" else "NP-hard",
            label,
        )
        require(text, "58.799" if label == "pt" else "58,799", label)
        require(text, "83.468" if label == "pt" else "83,468", label)
        require(
            text,
            "Essa avaliação não foi executada"
            if label == "pt"
            else "This evaluation has not been run",
            label,
        )
        for dataset in external["datasets"]:
            baseline = dataset["baseline_median_ns"] / 1e9
            screening = dataset["screening_median_ns"] / 1e9
            increase = -100 * dataset["time_saved_fraction"]
            expected_numbers = (
                f"{baseline:.3f}",
                f"{screening:.3f}",
                f"{increase:.1f}%",
            )
            for number in expected_numbers:
                require(
                    text,
                    number.replace(".", ",") if label == "pt" else number,
                    label,
                )
        tags = [int(tag) for tag in re.findall(r"\\tag\{(\d+)\}", text)]
        assert tags == list(range(1, 29))
        if ".md" in text:
            raise AssertionError(f"{label}: referência a documento interno")
    assert "versão" not in pt.casefold()
    assert "version" not in en.casefold()
    require(pt, "H3 permanece parcialmente sustentada, não confirmada.", "pt")
    require(en, "H3 remains partially supported rather than confirmed.", "en")
    return {
        "portuguese_sha256": sha256(PT),
        "english_sha256": sha256(EN),
        "portuguese_words": len(pt.split()),
        "english_words": len(en.split()),
    }


def audit_split_articles() -> dict[str, Any]:
    theory = THEORY_PT.read_text(encoding="utf-8")
    optimization = OPTIMIZATION_PT.read_text(encoding="utf-8")
    requirements = {
        "theory": (
            theory,
            (
                "# Leis Ótimas de Esparsidade, Realizabilidade e Representações Combinatórias de Perfis Minimax",
                r"\mathfrak O_k\ge\frac{k-1}{\ell-1}\mathfrak O_\ell",
                r"\mathfrak O_k(U_n)=\frac{k-1}{n+k-2}",
                "Teorema 5A (decomposição balanceada do valor de Bayes)",
                "Teorema 7A (construção inversa por blocos extremais)",
                "Teorema 7B (caracterização necessária e suficiente)",
                "Corolário 9C (cota adaptativa pelo posto local)",
                "Teorema 9A (optimalidade da constante métrica pareada)",
                "Teorema 9B (falha da constante escalar em métricas gerais)",
                "Teorema 10A (representação hipergáfica ponderada)",
                "Teorema 10B (realizabilidade convexa vetorial ampliada)",
                "Corolário 10C (dimensão mínima ampliada)",
                "Teorema 10D (rigidez das componentes extremais)",
                "Teorema 11A (envelope gráfico universal do perfil escalar)",
                "Teorema 11B (realização ponderada com cinco históricos)",
                "Teorema 11C (restrição de cardinalidade exata em grafos ponderados)",
                "Corolário 4A (compressão por um único grafo pareado)",
                "Teorema 7C (realizabilidade exata para três históricos)",
                "Proposição 5A (caracterização da fusão universal)",
                "Teorema 14A (a ordem crítica não é monotônica sob pós-processamento)",
                "Teorema 15A (instabilidade extrema da ordem crítica)",
                "Teorema 15B (estabilidade por deficiência)",
                r"\frac{\binom{k-1}{r}}{\binom{\ell-1}{r}}",
                "3/1001",
                "1536/5005",
                "NP-completo",
                "W[1]-difícil",
                r"d_{\mathrm{ef}}+1",
                "Compressão determinística de priors",
                "monotonicidade informacional",
                "88 declarações públicas compiladas",
            ),
        ),
        "optimization": (
            optimization,
            (
                "# Otimização Certificada de Representações por Testemunhas Minimax",
                "eliminação segura",
                "Intervenção privada ideal",
                "benefício não submodular",
                "1.820",
                "1.107",
                "43.173",
                "899 candidatas",
                "173,5%",
                "182,1%",
                "143 certificados exatos",
                "17 gaps positivos",
                "150 de 160",
                "1.000 de 1.000",
                "não reescreveu o catálogo clínico",
            ),
        ),
    }
    for label, (text, snippets) in requirements.items():
        for forbidden in ("EMAR-SB", "TORM", ".md"):
            if forbidden in text:
                raise AssertionError(f"{label}: marcador interno presente: {forbidden}")
        assert "versão" not in text.casefold()
        for snippet in snippets:
            require(text, snippet, label)
        lines = text.splitlines()
        assert sum(line.strip() == r"\[" for line in lines) == sum(
            line.strip() == r"\]" for line in lines
        )
        assert sum(line.strip() == "$$" for line in lines) % 2 == 0
        assert sum(line.strip().startswith("```") for line in lines) % 2 == 0
        headings = [line.strip() for line in lines if line.startswith("#")]
        assert len(headings) == len(set(headings))
        body, references = text.split("## Referências", 1)
        entries = {int(value) for value in re.findall(r"(?m)^(\d+)\. ", references)}
        cited: set[int] = set()
        for group in re.findall(r"\[([1-9][0-9,; –—-]*)\]", body):
            for left, right in re.findall(
                r"(\d+)(?:\s*(?:--|–|—|-)\s*(\d+))?", group
            ):
                if right:
                    cited.update(range(int(left), int(right) + 1))
                else:
                    cited.add(int(left))
        assert cited == entries
    theory_tags = [int(value) for value in re.findall(r"\\tag\{(\d+)\}", theory)]
    optimization_tags = [
        int(value) for value in re.findall(r"\\tag\{(\d+)\}", optimization)
    ]
    assert theory_tags == list(range(1, 36))
    assert optimization_tags == list(range(1, 16))
    return {
        "theory_sha256": sha256(THEORY_PT),
        "theory_words": len(theory.split()),
        "optimization_sha256": sha256(OPTIMIZATION_PT),
        "optimization_words": len(optimization.split()),
    }


def main() -> int:
    output = {
        "status": "publication_audit_passed",
        "core": audit_core(),
        "structural": audit_structural(),
        "lean": audit_lean(),
        "rational_solver": audit_rational_solver(),
        "provenance": audit_provenance(),
        "synthetic": audit_synthetic(),
        "vitaldb": audit_vitaldb(),
        "external_benchmark": audit_external_benchmark(),
        "articles": audit_articles(),
        "split_articles": audit_split_articles(),
    }
    path = RESULTS / "publication_audit.json"
    path.write_text(
        json.dumps(output, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(output, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
