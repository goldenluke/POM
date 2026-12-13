#!/usr/bin/env python3
"""Reverifica resultados confirmatórios e produz o manifesto final."""

from __future__ import annotations

import json
from fractions import Fraction as F
from pathlib import Path

from confirmation_controls import phase_revealed_block
from confirmation_statistics import (
    bootstrap_percentile_interval,
    exact_two_sided_sign_pvalue,
    mean_fraction,
    outcome,
    paired_differences,
)
from data_pipeline import disjoint_blocks, load_stage_records, sha256
from run_development import exact_text
from stage_evaluator import StageEvaluator
from stage_gate import authorization


ROOT = Path(__file__).resolve().parent


def main() -> int:
    gate = authorization("confirmation")
    if not gate["authorized"]:
        print(json.dumps(gate, indent=2, sort_keys=True, ensure_ascii=False))
        return 2
    config = json.loads((ROOT / "config" / "metadata_protocol.json").read_text(encoding="utf-8"))
    selected_path = ROOT / "results" / "selected_representations.json"
    analysis_path = ROOT / "results" / "confirmation_analysis.json"
    result_path = ROOT / "results" / "confirmation_result.json"
    predictive_path = ROOT / "results" / "confirmation_predictive_result.json"
    controls_path = ROOT / "private" / "confirmation_controls.json"
    selected = json.loads(selected_path.read_text(encoding="utf-8"))
    analysis = json.loads(analysis_path.read_text(encoding="utf-8"))
    result = json.loads(result_path.read_text(encoding="utf-8"))
    controls = json.loads(controls_path.read_text(encoding="utf-8"))
    if result.get("protocol_sha256") != gate["protocol_sha256"]:
        raise ValueError("resultado confirmatório referencia outro protocolo")
    if result.get("predictive_result_sha256") != sha256(predictive_path):
        raise ValueError("hash do resultado preditivo divergente")
    if result.get("controls_private_sha256") != sha256(controls_path):
        raise ValueError("hash dos controles divergente")

    records, data_audit = load_stage_records("confirmation")
    blocks, _ = disjoint_blocks(
        records,
        config["split"]["block_order_salt"],
        config["primary_comparison"]["confirmation_block_size"],
    )
    representations = {
        name: tuple(selected[name])
        for name in ("guided", "random_baseline", "uniform", "coverage_weighted")
    }
    evaluator = StageEvaluator("confirmation", blocks, gate["protocol_sha256"])
    evaluations = {allocation: evaluator(allocation) for allocation in set(representations.values())}
    for name, allocation in representations.items():
        expected = result["representations"][name]["certificate_bundle_sha256"]
        if evaluations[allocation]["certificate_bundle_sha256"] != expected:
            raise ValueError(f"certificado confirmatório divergente: {name}")

    differences = paired_differences(
        [item["risk"] for item in evaluations[representations["guided"]]["block_results"]],
        [item["risk"] for item in evaluations[representations["uniform"]]["block_results"]],
    )
    interval = bootstrap_percentile_interval(
        differences,
        seed=analysis["bootstrap_seed"],
        replicates=analysis["bootstrap_replicates"],
    )
    if [exact_text(value) for value in differences] != result["primary"]["paired_differences"]:
        raise ValueError("diferenças pareadas divergentes")
    if [exact_text(value) for value in interval] != result["primary"]["bootstrap_interval_95"]:
        raise ValueError("intervalo bootstrap divergente")
    if exact_text(mean_fraction(differences)) != result["primary"]["mean_difference"]:
        raise ValueError("média pareada divergente")
    if exact_text(exact_two_sided_sign_pvalue(differences)) != result["primary"]["exact_sign_test_pvalue"]:
        raise ValueError("teste de sinais divergente")
    if outcome(interval, len(blocks), analysis["minimum_complete_blocks"]) != result["outcome"]:
        raise ValueError("classificação confirmatória divergente")

    for name in ("guided", "uniform"):
        allocation = representations[name]
        stored = controls[name]["phase_revealed"]
        if len(stored) != len(blocks):
            raise ValueError("número de controles divergente")
        for index, block in enumerate(blocks):
            verified = phase_revealed_block(block, allocation)
            if exact_text(verified["risk"]) != stored[index]["risk"]:
                raise ValueError(f"controle de fase divergente: {name}:{index}")

    artifact_paths = [
        ROOT / "results" / "protocol_manifest.json",
        ROOT / "config" / "frozen_after_development.json",
        ROOT / "config" / "frozen_before_validation.json",
        ROOT / "config" / "frozen_after_validation.json",
        ROOT / "results" / "development_result.json",
        ROOT / "results" / "development_candidate_catalog.json",
        ROOT / "results" / "validation_result.json",
        ROOT / "results" / "validation_candidate_results.json",
        selected_path,
        analysis_path,
        result_path,
        predictive_path,
        controls_path,
        ROOT / "private" / "development_download_manifest.json",
        ROOT / "private" / "validation_download_manifest.json",
        ROOT / "private" / "confirmation_download_manifest.json",
        Path(__file__),
    ]
    confirmation_certificates = sorted((ROOT / "private" / "confirmation_certificates").glob("*.json"))
    artifact_paths.extend(confirmation_certificates)
    manifest = {
        "status": "study_complete_and_reverified",
        "protocol_sha256": gate["protocol_sha256"],
        "outcome": result["outcome"],
        "confirmation_eligible_records": data_audit["eligible_records"],
        "confirmation_complete_blocks": len(blocks),
        "confirmation_exact_certificate_bundles": len(confirmation_certificates),
        "phase_revealed_control_certificates": 2 * len(blocks),
        "paired_statistics_recomputed": True,
        "all_downloaded_track_hashes_reverified": True,
        "identifiers_emitted": False,
        "artifact_sha256": {
            str(path.relative_to(ROOT)): sha256(path) for path in artifact_paths
        },
    }
    manifest_path = ROOT / "results" / "final_manifest.json"
    manifest_path.write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    final_lock = {
        "status": "study_complete",
        "protocol_sha256": gate["protocol_sha256"],
        "final_manifest_sha256": sha256(manifest_path),
        "confirmation_result_sha256": sha256(result_path),
        "predictive_result_sha256": sha256(predictive_path),
        "files_sha256": {
            "results/final_manifest.json": sha256(manifest_path),
            "results/confirmation_result.json": sha256(result_path),
            "results/confirmation_predictive_result.json": sha256(predictive_path),
        },
    }
    lock_path = ROOT / "config" / "study_complete.json"
    lock_path.write_text(
        json.dumps(final_lock, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
