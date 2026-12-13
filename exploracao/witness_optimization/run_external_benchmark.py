#!/usr/bin/env python3
"""Executa e registra o benchmark externo de triagem certificada."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from external_benchmark import (
    BANK_SIZE,
    OUTPUTS,
    PHASES,
    REPRESENTATIONS,
    TIMING_REPEATS,
    load_benchmark_datasets,
    run_dataset_benchmark,
    serialize_payload,
)


ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results"
OUTPUT = RESULTS / "external_benchmark.json"
MANIFEST = RESULTS / "external_benchmark_manifest.json"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    dataset_results = []
    for dataset in load_benchmark_datasets():
        print(
            f"[external:{dataset.name}] histories={len(dataset.targets)}",
            flush=True,
        )
        result = run_dataset_benchmark(dataset)
        dataset_results.append(result)
        print(
            f"[external:{dataset.name}] eliminated={result['eliminated']} "
            f"saved={100 * result['time_saved_fraction']:.1f}%",
            flush=True,
        )

    payload = {
        "status": "external_benchmark_complete",
        "classification": "exploratory_external_domain_benchmark",
        "protocol": {
            "datasets": 3,
            "representations_per_dataset": REPRESENTATIONS,
            "representations_total": REPRESENTATIONS * len(dataset_results),
            "outputs": OUTPUTS,
            "stochastic_phases": PHASES,
            "initial_bank_size": BANK_SIZE,
            "timing_repeats": TIMING_REPEATS,
            "loss": "absolute",
            "kernel_construction_timed": False,
            "kernel_construction_reason": (
                "identical precomputed kernels are consumed by both strategies"
            ),
            "target_blind_representation_construction": True,
            "discard_rule": "exact_fraction_bank_lower_bound >= incumbent_upper",
        },
        "datasets": dataset_results,
        "summary": {
            "histories_total": sum(row["histories"] for row in dataset_results),
            "representations_total": sum(
                row["representations"] for row in dataset_results
            ),
            "eliminated_total": sum(row["eliminated"] for row in dataset_results),
            "false_discards_total": sum(
                row["false_discards"] for row in dataset_results
            ),
            "all_best_upper_bounds_preserved": all(
                row["best_upper_preserved"] for row in dataset_results
            ),
        },
        "interpretation_boundary": {
            "supports": [
                "safe screening on three frozen finite catalogs",
                "operation with 128, 192, and 256 histories",
                "cross-domain exploratory evidence",
            ],
            "does_not_establish": [
                "independent replication",
                "clinical utility",
                "industrial scalability",
                "performance on millions of representations",
                "classification quality for digit labels",
            ],
        },
    }
    RESULTS.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(serialize_payload(payload), encoding="utf-8")
    code_files = (
        Path(__file__),
        ROOT / "external_benchmark.py",
        ROOT.parent
        / "pom_clinical_audit"
        / "src"
        / "pom_audit"
        / "finite_solver.py",
        ROOT.parent
        / "pom_clinical_audit"
        / "src"
        / "pom_audit"
        / "general_kernel.py",
    )
    manifest = {
        "status": "external_benchmark_artifacts_hashed",
        "result": str(OUTPUT.relative_to(ROOT)),
        "result_sha256": sha256(OUTPUT),
        "code_sha256": {
            str(path.relative_to(ROOT.parent)): sha256(path)
            for path in code_files
        },
    }
    MANIFEST.write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            {
                "status": payload["status"],
                **payload["summary"],
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
