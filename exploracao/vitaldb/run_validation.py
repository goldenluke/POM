#!/usr/bin/env python3
"""Avalia o catálogo congelado e seleciona representações na validação."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from data_pipeline import disjoint_blocks, load_stage_records, sha256
from run_development import distribution_summary, public_summary
from stage_evaluator import StageEvaluator, select_method, summary_with_method
from stage_gate import authorization


ROOT = Path(__file__).resolve().parent


def parser() -> argparse.ArgumentParser:
    command = argparse.ArgumentParser()
    command.add_argument("--workers", type=int, default=1)
    return command


def main() -> int:
    args = parser().parse_args()
    gate = authorization("validation")
    if not gate["authorized"]:
        print(json.dumps(gate, indent=2, sort_keys=True, ensure_ascii=False))
        return 2
    catalog_path = ROOT / "results" / "development_candidate_catalog.json"
    plan_path = ROOT / "results" / "validation_plan.json"
    catalog = json.loads(catalog_path.read_text(encoding="utf-8"))
    plan = json.loads(plan_path.read_text(encoding="utf-8"))
    if (
        catalog.get("protocol_sha256") != gate["protocol_sha256"]
        or plan.get("protocol_sha256") != gate["protocol_sha256"]
        or plan.get("candidate_catalog_sha256") != sha256(catalog_path)
        or plan.get("candidate_generation_allowed") is not False
    ):
        raise ValueError("catálogo ou plano de validação divergente")

    config = json.loads((ROOT / "config" / "metadata_protocol.json").read_text(encoding="utf-8"))
    records, data_audit = load_stage_records("validation")
    blocks, remainder = disjoint_blocks(
        records,
        config["split"]["block_order_salt"],
        config["primary_comparison"]["confirmation_block_size"],
    )
    if not blocks:
        raise ValueError("nenhum bloco completo de validação")
    evaluator = StageEvaluator(
        "validation",
        blocks,
        gate["protocol_sha256"],
        workers=args.workers,
    )
    evaluations: dict[tuple[int, ...], dict] = {}
    entries = sorted(catalog["entries"], key=lambda entry: tuple(entry["allocation"]))
    for entry in entries:
        allocation = tuple(entry["allocation"])
        evaluations[allocation] = evaluator(allocation)

    guided = select_method(entries, evaluations, "certificate_guided")
    random_baseline = select_method(entries, evaluations, "random_seeded")
    uniform = evaluations[tuple(plan["uniform_allocation"])]
    coverage = evaluations[tuple(plan["coverage_allocation"])]

    selected_path = ROOT / "results" / "selected_representations.json"
    selected = {
        "status": "selected_after_validation",
        "protocol_sha256": gate["protocol_sha256"],
        "candidate_catalog_sha256": sha256(catalog_path),
        "guided": list(guided["allocation"]),
        "random_baseline": list(random_baseline["allocation"]),
        "uniform": list(uniform["allocation"]),
        "coverage_weighted": list(coverage["allocation"]),
        "selection_used_confirmation_values": False,
        "identifiers_emitted": False,
    }
    selected_path.write_text(
        json.dumps(selected, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    candidate_results_path = ROOT / "results" / "validation_candidate_results.json"
    candidate_results = {
        "stage": "validation",
        "protocol_sha256": gate["protocol_sha256"],
        "candidate_catalog_sha256": sha256(catalog_path),
        "all_blocks_exactly_certified": True,
        "entries": [
            {
                **public_summary(evaluations[tuple(entry["allocation"])]),
                "methods": entry["methods"],
            }
            for entry in entries
        ],
    }
    candidate_results_path.write_text(
        json.dumps(candidate_results, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    result_path = ROOT / "results" / "validation_result.json"
    result = {
        "status": "validation_complete_exact",
        "protocol_sha256": gate["protocol_sha256"],
        "identifiers_emitted": False,
        "data_audit": data_audit,
        "complete_blocks": len(blocks),
        "block_size": len(blocks[0]),
        "unused_eligible_records": len(remainder),
        "target_summary": distribution_summary([record.target for record in records]),
        "coverage_summary": distribution_summary([record.coverage for record in records]),
        "evaluated_frozen_candidates": len(evaluations),
        "guided_selected": summary_with_method(guided, "certificate_guided"),
        "random_selected": summary_with_method(random_baseline, "random_seeded"),
        "uniform": summary_with_method(uniform, "uniform"),
        "coverage_weighted": summary_with_method(coverage, "coverage_weighted_target_blind"),
        "candidate_results_sha256": sha256(candidate_results_path),
        "selected_representations_sha256": sha256(selected_path),
    }
    result_path.write_text(
        json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
