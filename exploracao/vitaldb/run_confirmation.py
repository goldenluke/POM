#!/usr/bin/env python3
"""Executa uma única avaliação confirmatória das representações congeladas."""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from pathlib import Path

from confirmation_controls import fixed_phase_risk, phase_revealed_block
from confirmation_statistics import (
    bootstrap_percentile_interval,
    exact_two_sided_sign_pvalue,
    mean_fraction,
    outcome,
    paired_differences,
)
from data_pipeline import disjoint_blocks, load_stage_records, sha256
from predictive_models import evaluate_predictive_models
from run_development import distribution_summary, exact_payload, exact_text, public_summary
from stage_evaluator import StageEvaluator
from stage_gate import authorization


ROOT = Path(__file__).resolve().parent


def parser() -> argparse.ArgumentParser:
    command = argparse.ArgumentParser()
    command.add_argument("--workers", type=int, default=1)
    return command


def main() -> int:
    args = parser().parse_args()
    gate = authorization("confirmation")
    if not gate["authorized"]:
        print(json.dumps(gate, indent=2, sort_keys=True, ensure_ascii=False))
        return 2
    selected_path = ROOT / "results" / "selected_representations.json"
    analysis_path = ROOT / "results" / "confirmation_analysis.json"
    selected = json.loads(selected_path.read_text(encoding="utf-8"))
    analysis = json.loads(analysis_path.read_text(encoding="utf-8"))
    if (
        selected.get("protocol_sha256") != gate["protocol_sha256"]
        or analysis.get("protocol_sha256") != gate["protocol_sha256"]
        or analysis.get("selected_representations_sha256") != sha256(selected_path)
        or analysis.get("candidate_generation_allowed") is not False
    ):
        raise ValueError("seleção ou análise confirmatória divergente")

    config = json.loads((ROOT / "config" / "metadata_protocol.json").read_text(encoding="utf-8"))
    records, data_audit = load_stage_records("confirmation")
    blocks, remainder = disjoint_blocks(
        records,
        config["split"]["block_order_salt"],
        config["primary_comparison"]["confirmation_block_size"],
    )
    evaluator = StageEvaluator(
        "confirmation",
        blocks,
        gate["protocol_sha256"],
        workers=args.workers,
    )
    representations = {
        name: tuple(selected[name])
        for name in ("guided", "random_baseline", "uniform", "coverage_weighted")
    }
    evaluations = {
        allocation: evaluator(allocation)
        for allocation in sorted(set(representations.values()))
    }
    guided = evaluations[representations["guided"]]
    uniform = evaluations[representations["uniform"]]
    differences = paired_differences(
        [block["risk"] for block in guided["block_results"]],
        [block["risk"] for block in uniform["block_results"]],
    )
    interval = bootstrap_percentile_interval(
        differences,
        seed=analysis["bootstrap_seed"],
        replicates=analysis["bootstrap_replicates"],
    )
    primary_outcome = outcome(interval, len(blocks), analysis["minimum_complete_blocks"])

    control_payload: dict[str, dict] = {}
    for name in ("guided", "uniform"):
        allocation = representations[name]
        fixed = [fixed_phase_risk(block, allocation) for block in blocks]
        revealed = [phase_revealed_block(block, allocation) for block in blocks]
        control_payload[name] = {
            "allocation": list(allocation),
            "fixed_phase_zero_risks": fixed,
            "phase_revealed": revealed,
        }
    private_control_path = ROOT / "private" / "confirmation_controls.json"
    private_control_path.write_text(
        json.dumps(exact_payload(control_payload), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    controls = {
        name: {
            "fixed_phase_zero_mean_risk": exact_text(
                mean_fraction(payload["fixed_phase_zero_risks"])
            ),
            "phase_revealed_mean_risk": exact_text(
                mean_fraction([item["risk"] for item in payload["phase_revealed"]])
            ),
            "phase_revealed_additional_bits": 5,
        }
        for name, payload in control_payload.items()
    }

    development_records, _ = load_stage_records("development")
    validation_records, _ = load_stage_records("validation")
    predictive = evaluate_predictive_models(
        development_records + validation_records,
        records,
        representations,
    )
    predictive_path = ROOT / "results" / "confirmation_predictive_result.json"
    predictive_payload = {
        "status": "secondary_predictive_evaluation_complete",
        "protocol_sha256": gate["protocol_sha256"],
        "training_records": len(development_records) + len(validation_records),
        "confirmation_records": len(records),
        "identifiers_emitted": False,
        "results": predictive,
    }
    predictive_path.write_text(
        json.dumps(predictive_payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    result = {
        "status": "confirmation_complete",
        "outcome": primary_outcome,
        "protocol_sha256": gate["protocol_sha256"],
        "identifiers_emitted": False,
        "data_audit": data_audit,
        "complete_blocks": len(blocks),
        "block_size": len(blocks[0]) if blocks else 0,
        "unused_eligible_records": len(remainder),
        "target_summary": distribution_summary([record.target for record in records]),
        "coverage_summary": distribution_summary([record.coverage for record in records]),
        "representations": {
            name: public_summary(evaluations[allocation])
            for name, allocation in representations.items()
        },
        "primary": {
            "estimand": "guided_selected_minus_uniform_mean_exact_minimax_risk_by_block",
            "paired_differences": [exact_text(value) for value in differences],
            "mean_difference": exact_text(mean_fraction(differences)),
            "mean_difference_float": float(mean_fraction(differences)),
            "bootstrap_interval_95": [exact_text(interval[0]), exact_text(interval[1])],
            "bootstrap_interval_95_float": [float(interval[0]), float(interval[1])],
            "bootstrap_replicates": analysis["bootstrap_replicates"],
            "bootstrap_seed": analysis["bootstrap_seed"],
            "exact_sign_test_pvalue": exact_text(exact_two_sided_sign_pvalue(differences)),
        },
        "controls": controls,
        "controls_private_sha256": sha256(private_control_path),
        "predictive_result_sha256": sha256(predictive_path),
    }
    result_path = ROOT / "results" / "confirmation_result.json"
    result_path.write_text(
        json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
