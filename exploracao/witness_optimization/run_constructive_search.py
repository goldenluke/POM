#!/usr/bin/env python3
"""Busca local exploratória ordenada por testemunhas duais no VitalDB.

O experimento usa os riscos do catálogo exaustivo apenas como oráculo de
avaliação das candidatas efetivamente consultadas. A ordem de consulta do
método proposto depende exclusivamente dos priors ótimos da representação
corrente. Todos os dados de confirmação já haviam sido revelados; portanto,
o resultado é exploratório e não uma validação confirmatória de H3.
"""

from __future__ import annotations

import hashlib
import json
import random
import time
from fractions import Fraction as F
from pathlib import Path
from typing import Any, Mapping, Sequence

from analysis_core import build_kernel
from exact_vertex_repair import solve_kernel_exact_exploratory
from pom_audit.general_kernel import dual_bayes_certificate
from run_vitaldb_exploratory import (
    allocation_name,
    exact_text,
    load_confirmation_blocks,
    serialize,
)


ROOT = Path(__file__).resolve().parent
CATALOG_PATH = ROOT / "results" / "vitaldb_exhaustive_catalog.json"
OUTPUT_PATH = ROOT / "results" / "vitaldb_constructive_search.json"
MANIFEST_PATH = ROOT / "results" / "vitaldb_constructive_search_manifest.json"
START = (1, 1, 1, 1, 1, 1, 1, 1)
TRIALS = 1000
MAX_GLOBAL_EVALUATIONS = 20


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def neighbors(allocation: Sequence[int]) -> tuple[tuple[int, ...], ...]:
    """Vizinhança por transferência de um bit sob o orçamento fixo de oito."""

    candidate_set: set[tuple[int, ...]] = set()
    for donor in range(len(allocation)):
        for recipient in range(len(allocation)):
            if donor == recipient or allocation[donor] == 0 or allocation[recipient] == 2:
                continue
            candidate = list(allocation)
            candidate[donor] -= 1
            candidate[recipient] += 1
            candidate_set.add(tuple(candidate))
    return tuple(sorted(candidate_set))


def read_catalog() -> tuple[dict[tuple[int, ...], F], dict[tuple[int, ...], float], dict[str, Any]]:
    payload = json.loads(CATALOG_PATH.read_text(encoding="utf-8"))
    risks = {
        tuple(row["allocation"]): F(row["mean_risk"])
        for row in payload["entries"]
    }
    seconds = {
        tuple(row["allocation"]): float(row["evaluation_seconds"])
        for row in payload["entries"]
    }
    return risks, seconds, payload


def optimal_block_priors(
    blocks: Sequence[Sequence[Any]],
    allocation: tuple[int, ...],
) -> tuple[tuple[F, ...], ...]:
    priors: list[tuple[F, ...]] = []
    for block in blocks:
        kernel, _ = build_kernel(block, allocation)
        targets = [record.target for record in block]
        result = solve_kernel_exact_exploratory(
            kernel,
            targets,
            [F(1, 20)] * len(block),
        )
        if not result["optimal"] or result["gap"] != 0:
            raise ArithmeticError("a representação corrente não possui certificado exato")
        priors.append(tuple(result["prior"]))
    return tuple(priors)


def fixed_prior_score(
    blocks: Sequence[Sequence[Any]],
    allocation: tuple[int, ...],
    priors: Sequence[Sequence[F]],
) -> F:
    bounds: list[F] = []
    for block, prior in zip(blocks, priors):
        kernel, _ = build_kernel(block, allocation)
        targets = [record.target for record in block]
        bounds.append(
            dual_bayes_certificate(
                kernel,
                targets,
                prior,
                [F(1, 20)] * len(block),
            )["value"]
        )
    return sum(bounds, F(0)) / len(bounds)


def witness_ordered_search(
    blocks: Sequence[Sequence[Any]],
    risks: Mapping[tuple[int, ...], F],
    evaluation_seconds: Mapping[tuple[int, ...], float],
    budget: int,
) -> dict[str, Any]:
    current = START
    best = START
    visited = {START}
    evaluations = 0
    scoring_seconds = 0.0
    prior_seconds = 0.0
    global_seconds = 0.0
    trace: list[dict[str, Any]] = []
    while evaluations < budget:
        candidates = [candidate for candidate in neighbors(current) if candidate not in visited]
        if not candidates:
            break
        before = time.perf_counter()
        priors = optimal_block_priors(blocks, current)
        prior_seconds += time.perf_counter() - before
        before = time.perf_counter()
        ranked = sorted(
            (
                (fixed_prior_score(blocks, candidate, priors), candidate)
                for candidate in candidates
            ),
            key=lambda item: (item[0], item[1]),
        )
        scoring_seconds += time.perf_counter() - before
        moved = False
        for lower_bound, candidate in ranked:
            if evaluations >= budget:
                break
            visited.add(candidate)
            evaluations += 1
            global_seconds += evaluation_seconds[candidate]
            if lower_bound > risks[candidate]:
                raise ArithmeticError("limite dual excede o risco exato da candidata")
            improved = risks[candidate] < risks[current]
            if risks[candidate] < risks[best]:
                best = candidate
            trace.append(
                {
                    "evaluation": evaluations,
                    "from": current,
                    "candidate": candidate,
                    "fixed_prior_lower_bound": lower_bound,
                    "exact_risk": risks[candidate],
                    "improved_current": improved,
                }
            )
            if improved:
                current = candidate
                moved = True
                break
        if not moved:
            break
    return {
        "start": START,
        "budget": budget,
        "evaluations": evaluations,
        "visited_including_start": len(visited),
        "final": current,
        "final_risk": risks[current],
        "best": best,
        "best_risk": risks[best],
        "reached_global_best": risks[best] == min(risks.values()),
        "prior_extraction_seconds": prior_seconds,
        "candidate_scoring_seconds": scoring_seconds,
        "reference_global_evaluation_seconds": global_seconds,
        "serial_equivalent_total_seconds": prior_seconds + scoring_seconds + global_seconds,
        "trace": trace,
    }


def random_ordered_search(
    risks: Mapping[tuple[int, ...], F],
    evaluation_seconds: Mapping[tuple[int, ...], float],
    budget: int,
    seed: int,
) -> dict[str, Any]:
    generator = random.Random(seed)
    current = START
    best = START
    visited = {START}
    evaluations = 0
    global_seconds = 0.0
    while evaluations < budget:
        candidates = [candidate for candidate in neighbors(current) if candidate not in visited]
        generator.shuffle(candidates)
        if not candidates:
            break
        moved = False
        for candidate in candidates:
            if evaluations >= budget:
                break
            visited.add(candidate)
            evaluations += 1
            global_seconds += evaluation_seconds[candidate]
            if risks[candidate] < risks[best]:
                best = candidate
            if risks[candidate] < risks[current]:
                current = candidate
                moved = True
                break
        if not moved:
            break
    return {
        "seed": seed,
        "evaluations": evaluations,
        "best": best,
        "best_risk": risks[best],
        "reached_global_best": risks[best] == min(risks.values()),
        "reference_global_evaluation_seconds": global_seconds,
    }


def quantile(ordered: Sequence[F], numerator: int, denominator: int) -> F:
    if not ordered:
        raise ValueError("quantil de sequência vazia")
    index = ((len(ordered) - 1) * numerator) // denominator
    return ordered[index]


def main() -> int:
    risks, evaluation_seconds, catalog = read_catalog()
    blocks = load_confirmation_blocks()
    if START not in risks or len(risks) != 1107 or len(blocks) != 39:
        raise ArithmeticError("catálogo ou blocos incompatíveis com o protocolo")
    witness = witness_ordered_search(
        blocks,
        risks,
        evaluation_seconds,
        MAX_GLOBAL_EVALUATIONS,
    )
    random_trials = [
        random_ordered_search(risks, evaluation_seconds, MAX_GLOBAL_EVALUATIONS, seed)
        for seed in range(TRIALS)
    ]
    random_risks = sorted(trial["best_risk"] for trial in random_trials)
    witness_risk = witness["best_risk"]
    random_summary = {
        "trials": TRIALS,
        "budget_per_trial": MAX_GLOBAL_EVALUATIONS,
        "minimum_best_risk": random_risks[0],
        "q25_best_risk": quantile(random_risks, 1, 4),
        "median_best_risk": quantile(random_risks, 1, 2),
        "q75_best_risk": quantile(random_risks, 3, 4),
        "maximum_best_risk": random_risks[-1],
        "trials_better_than_witness": sum(value < witness_risk for value in random_risks),
        "trials_equal_to_witness": sum(value == witness_risk for value in random_risks),
        "trials_reaching_global_best": sum(
            trial["reached_global_best"] for trial in random_trials
        ),
        "mean_reference_global_evaluation_seconds": sum(
            trial["reference_global_evaluation_seconds"] for trial in random_trials
        )
        / TRIALS,
    }
    output = {
        "status": "exploratory_constructive_comparison_complete",
        "classification": "exploratory_reanalysis_of_revealed_confirmation_data",
        "hypothesis": "dual_witnesses_can_order_same_budget_local_interventions",
        "neighborhood": "one_bit_transfer_between_two_of_eight_packets",
        "global_evaluation_budget": MAX_GLOBAL_EVALUATIONS,
        "catalog_best": catalog["best"],
        "witness_ordered": witness,
        "random_ordered": random_summary,
        "random_trial_results": random_trials,
        "interpretation_boundary": {
            "same_bit_budget": True,
            "same_global_evaluation_budget": True,
            "witness_scoring_has_additional_cost": True,
            "all_confirmation_values_already_revealed": True,
            "independent_confirmation_required": True,
        },
    }
    OUTPUT_PATH.write_text(
        json.dumps(serialize(output), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    manifest = {
        "status": "constructive_search_artifacts_hashed",
        "files_sha256": {
            str(OUTPUT_PATH.relative_to(ROOT)): sha256(OUTPUT_PATH),
            str(CATALOG_PATH.relative_to(ROOT)): sha256(CATALOG_PATH),
            str(Path(__file__).relative_to(ROOT)): sha256(Path(__file__)),
            "exact_vertex_repair.py": sha256(ROOT / "exact_vertex_repair.py"),
        },
        "fixed_constants": {
            "start": allocation_name(START),
            "trials": TRIALS,
            "maximum_global_evaluations": MAX_GLOBAL_EVALUATIONS,
        },
    }
    MANIFEST_PATH.write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            {
                "witness_best": exact_text(witness_risk),
                "witness_evaluations": witness["evaluations"],
                "witness_reached_global_best": witness["reached_global_best"],
                "random_median": exact_text(random_summary["median_best_risk"]),
                "random_better": random_summary["trials_better_than_witness"],
                "random_equal": random_summary["trials_equal_to_witness"],
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
