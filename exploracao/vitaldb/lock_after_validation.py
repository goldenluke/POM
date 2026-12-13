#!/usr/bin/env python3
"""Verifica a seleção validada e congela a análise confirmatória."""

from __future__ import annotations

import json
from fractions import Fraction as F
from pathlib import Path

from data_pipeline import disjoint_blocks, load_stage_records, sha256
from stage_evaluator import StageEvaluator
from stage_gate import authorization


ROOT = Path(__file__).resolve().parent


def selected_from_results(entries: list[dict], method: str) -> tuple[int, ...]:
    eligible = [entry for entry in entries if method in entry["methods"]]
    if not eligible:
        raise ValueError(f"método sem candidatas: {method}")
    best = min(eligible, key=lambda entry: (F(entry["mean_risk"]), tuple(entry["allocation"])))
    return tuple(best["allocation"])


def main() -> int:
    gate = authorization("validation")
    if not gate["authorized"]:
        print(json.dumps(gate, indent=2, sort_keys=True, ensure_ascii=False))
        return 2
    paths = {
        "result": ROOT / "results" / "validation_result.json",
        "candidates": ROOT / "results" / "validation_candidate_results.json",
        "selected": ROOT / "results" / "selected_representations.json",
    }
    if any(not path.is_file() for path in paths.values()):
        raise FileNotFoundError("saídas de validação incompletas")
    result = json.loads(paths["result"].read_text(encoding="utf-8"))
    candidates = json.loads(paths["candidates"].read_text(encoding="utf-8"))
    selected = json.loads(paths["selected"].read_text(encoding="utf-8"))
    protocol_hash = gate["protocol_sha256"]
    if any(payload.get("protocol_sha256") != protocol_hash for payload in (result, candidates, selected)):
        raise ValueError("saída de validação referencia outro protocolo")
    if result.get("status") != "validation_complete_exact" or not candidates.get("all_blocks_exactly_certified"):
        raise ValueError("validação não foi certificada integralmente")
    if tuple(selected["guided"]) != selected_from_results(candidates["entries"], "certificate_guided"):
        raise ValueError("seleção orientada não minimiza o risco validado")
    if tuple(selected["random_baseline"]) != selected_from_results(candidates["entries"], "random_seeded"):
        raise ValueError("seleção aleatória não minimiza o risco validado")

    config = json.loads((ROOT / "config" / "metadata_protocol.json").read_text(encoding="utf-8"))
    records, _ = load_stage_records("validation")
    blocks, _ = disjoint_blocks(
        records,
        config["split"]["block_order_salt"],
        config["primary_comparison"]["confirmation_block_size"],
    )
    evaluator = StageEvaluator("validation", blocks, protocol_hash)
    certificate_files: dict[str, str] = {}
    for entry in candidates["entries"]:
        allocation = tuple(entry["allocation"])
        verified = evaluator(allocation)
        if verified["certificate_bundle_sha256"] != entry["certificate_bundle_sha256"]:
            raise ValueError(f"hash de certificado de validação divergente: {allocation}")
        path = evaluator.path(allocation)
        certificate_files[str(path.relative_to(ROOT))] = sha256(path)

    analysis_path = ROOT / "results" / "confirmation_analysis.json"
    analysis = {
        "status": "confirmation_analysis_frozen",
        "protocol_sha256": protocol_hash,
        "selected_representations_sha256": sha256(paths["selected"]),
        "candidate_generation_allowed": False,
        "primary_comparison": "guided_selected_minus_uniform_paired_by_disjoint_block",
        "bootstrap_replicates": 10000,
        "bootstrap_seed": config["primary_comparison"]["candidate_rule"]["confirmation_bootstrap_seed"],
        "bootstrap_interval": "nearest_rank_percentiles_0.025_and_0.975_of_paired_block_mean",
        "minimum_complete_blocks": 25,
        "success_rule": "upper_endpoint_strictly_below_zero",
        "supporting_test": "exact_two_sided_binomial_sign_test_excluding_zero_differences",
        "controls": ["fixed_phase_zero", "phase_revealed_with_five_additional_bits"],
        "predictive_features": "per_packet_empirical_code_probabilities_over_30_phases",
        "predictive_training": "development_plus_validation_subjects",
        "predictive_test": "all_eligible_confirmation_subjects",
        "predictive_models": {
            "ridge": "standardized_RidgeCV_alphas_0.01_0.1_1_10_100_five_fold_seed_20261212_MAE",
            "histogram_gradient_boosting": "learning_rate_0.05_max_iter_200_max_leaf_nodes_15_l2_1_seed_20261212"
        }
    }
    analysis_path.write_text(
        json.dumps(analysis, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    files = {
        str(path.relative_to(ROOT)): sha256(path) for path in paths.values()
    }
    files[str(analysis_path.relative_to(ROOT))] = sha256(analysis_path)
    files.update(certificate_files)
    lock = {
        "status": "locked_after_validation",
        "protocol_sha256": protocol_hash,
        "validation_result_sha256": sha256(paths["result"]),
        "selected_representation_sha256": sha256(paths["selected"]),
        "confirmation_analysis_sha256": sha256(analysis_path),
        "files_sha256": dict(sorted(files.items())),
    }
    lock_path = ROOT / "config" / "frozen_after_validation.json"
    lock_path.write_text(
        json.dumps(lock, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(lock, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
