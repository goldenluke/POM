#!/usr/bin/env python3
"""Reproduz e cronometra a triagem exata no catálogo de 1.820 estrelas."""

from __future__ import annotations

import hashlib
import itertools
import json
import statistics
import time
from fractions import Fraction as F
from pathlib import Path
from typing import Callable, Iterable, Sequence


ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results"
INCUMBENT = F(1, 3)
DENOMINATOR = 12
LEAVES = 4


def compositions(total: int, parts: int) -> Iterable[tuple[int, ...]]:
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first, *rest)


def catalog() -> tuple[tuple[int, ...], ...]:
    return tuple(compositions(DENOMINATOR, LEAVES + 1))


def global_risk(candidate: Sequence[int]) -> F:
    conflicting_mass = F(sum(candidate[:LEAVES]), DENOMINATOR)
    return conflicting_mass / (1 + conflicting_mass)


def fixed_prior_bound(candidate: Sequence[int], prior: Sequence[F]) -> F:
    center = prior[0]
    return sum(
        (
            min(center * F(candidate[leaf], DENOMINATOR), prior[leaf + 1])
            for leaf in range(LEAVES)
        ),
        F(0),
    )


def sparse_bank() -> tuple[tuple[F, ...], ...]:
    bank: list[tuple[F, ...]] = []
    for left, right in itertools.combinations(range(LEAVES), 2):
        prior = [F(2, 3)] + [F(0)] * LEAVES
        prior[left + 1] = F(1, 6)
        prior[right + 1] = F(1, 6)
        bank.append(tuple(prior))
    return tuple(bank)


def global_bank() -> tuple[tuple[F, ...], ...]:
    patterns = sorted(set(itertools.permutations((1, 1, 5, 5))))
    return tuple(
        (F(1, 2), *(F(value, 24) for value in pattern))
        for pattern in patterns
    )


def screen_prior_bank(candidate: Sequence[int], bank: Sequence[Sequence[F]]) -> tuple[bool, int]:
    checks = 0
    for prior in bank:
        checks += 1
        if fixed_prior_bound(candidate, prior) >= INCUMBENT:
            return True, checks
    return False, checks


def screen_order_two(candidate: Sequence[int]) -> tuple[bool, int]:
    checks = 0
    for mass in candidate[:LEAVES]:
        checks += 1
        if mass >= 6:
            return True, checks
    return False, checks


def screen_order_three(candidate: Sequence[int]) -> tuple[bool, int]:
    checks = 0
    for left, right in itertools.combinations(range(LEAVES), 2):
        checks += 1
        if candidate[left] + candidate[right] >= 6:
            return True, checks
    return False, checks


def screen_closed_form_specialized(candidate: Sequence[int]) -> tuple[bool, int]:
    """Comparador ótimo específico da família fechada e da incumbente fixada."""

    return sum(candidate[:LEAVES]) >= 6, 1


Screen = Callable[[Sequence[int]], tuple[bool, int]]


def evaluate_strategy(
    candidates: Sequence[Sequence[int]],
    screen: Screen | None,
) -> dict[str, object]:
    started = time.perf_counter_ns()
    eliminated: list[int] = []
    survivors: list[int] = []
    screening_checks = 0
    survivor_risks: list[F] = []
    for index, candidate in enumerate(candidates):
        discard = False
        if screen is not None:
            discard, checks = screen(candidate)
            screening_checks += checks
        if discard:
            eliminated.append(index)
        else:
            survivors.append(index)
            survivor_risks.append(global_risk(candidate))
    elapsed = time.perf_counter_ns() - started
    return {
        "elapsed_ns": elapsed,
        "eliminated": eliminated,
        "survivors": survivors,
        "screening_checks": screening_checks,
        "global_risk_evaluations": len(survivors),
        "best_survivor_risk": min(survivor_risks) if survivor_risks else None,
    }


def benchmark(
    candidates: Sequence[Sequence[int]],
    screen: Screen | None,
    repeats: int,
) -> dict[str, object]:
    for _ in range(3):
        evaluate_strategy(candidates, screen)
    runs = [evaluate_strategy(candidates, screen) for _ in range(repeats)]
    reference = runs[0]
    if any(run["eliminated"] != reference["eliminated"] for run in runs[1:]):
        raise ArithmeticError("estratégia não determinística")
    elapsed = [int(run["elapsed_ns"]) for run in runs]
    return {
        **{key: value for key, value in reference.items() if key != "elapsed_ns"},
        "timing_repeats": repeats,
        "median_elapsed_ns": int(statistics.median(elapsed)),
        "minimum_elapsed_ns": min(elapsed),
        "maximum_elapsed_ns": max(elapsed),
    }


def fraction_text(value: F | None) -> str | None:
    return None if value is None else str(value)


def serializable(value: object) -> object:
    if isinstance(value, F):
        return fraction_text(value)
    if isinstance(value, dict):
        return {str(key): serializable(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [serializable(item) for item in value]
    return value


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def main() -> int:
    candidates = catalog()
    if len(candidates) != 1820 or len(set(candidates)) != 1820:
        raise ArithmeticError("catálogo não possui 1.820 composições distintas")
    exact_risks = tuple(global_risk(candidate) for candidate in candidates)
    better = {index for index, risk in enumerate(exact_risks) if risk < INCUMBENT}
    if len(better) != 126:
        raise ArithmeticError("número de candidatas melhores divergente")

    sparse = sparse_bank()
    global_priors = global_bank()
    strategies: dict[str, Screen | None] = {
        "no_screening": None,
        "one_global_prior": lambda candidate: screen_prior_bank(candidate, global_priors[:1]),
        "threshold_order_2": screen_order_two,
        "six_sparse_priors": lambda candidate: screen_prior_bank(candidate, sparse),
        "six_global_priors": lambda candidate: screen_prior_bank(candidate, global_priors),
        "combined_12_priors": lambda candidate: screen_prior_bank(candidate, sparse + global_priors),
        "threshold_order_3": screen_order_three,
        "closed_form_specialized": screen_closed_form_specialized,
    }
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
    results: dict[str, dict[str, object]] = {}
    for name, strategy in strategies.items():
        result = benchmark(candidates, strategy, repeats=51)
        eliminated = set(result["eliminated"])
        false_eliminations = eliminated & better
        if len(eliminated) != expected[name]:
            raise ArithmeticError(
                f"{name}: esperadas {expected[name]} eliminações, obtidas {len(eliminated)}"
            )
        if false_eliminations:
            raise ArithmeticError(f"{name}: eliminação incorreta de candidata melhor")
        results[name] = {
            "eliminated": len(eliminated),
            "remaining": len(candidates) - len(eliminated),
            "elimination_fraction": F(len(eliminated), len(candidates)),
            "elimination_percent": 100 * len(eliminated) / len(candidates),
            "false_eliminations": 0,
            "better_candidates_preserved": len(better),
            "screening_checks": result["screening_checks"],
            "global_risk_evaluations": result["global_risk_evaluations"],
            "best_survivor_risk": result["best_survivor_risk"],
            "timing_repeats": result["timing_repeats"],
            "median_elapsed_ns": result["median_elapsed_ns"],
            "minimum_elapsed_ns": result["minimum_elapsed_ns"],
            "maximum_elapsed_ns": result["maximum_elapsed_ns"],
        }

    baseline_ns = int(results["no_screening"]["median_elapsed_ns"])
    for result in results.values():
        result["median_time_ratio_vs_no_screening"] = (
            float(result["median_elapsed_ns"]) / baseline_ns
        )
        result["median_time_saved_fraction"] = 1 - (
            float(result["median_elapsed_ns"]) / baseline_ns
        )

    payload = {
        "status": "exact_catalog_and_timing_complete",
        "catalog": {
            "histories": 5,
            "deterministic_leaves": 4,
            "outputs": 5,
            "probability_denominator": DENOMINATOR,
            "candidates": len(candidates),
            "incumbent_risk": INCUMBENT,
            "strictly_better_candidates": len(better),
        },
        "banks": {
            "sparse": sparse,
            "global": global_priors,
            "combined_size": len(sparse + global_priors),
        },
        "results": results,
        "candidate_audit": [
            {
                "composition": candidate,
                "global_risk": exact_risks[index],
                "strictly_better_than_incumbent": index in better,
                "discarded_by": [
                    name
                    for name, strategy in strategies.items()
                    if strategy is not None and strategy(candidate)[0]
                ],
            }
            for index, candidate in enumerate(candidates)
        ],
        "interpretation_boundary": {
            "elimination_safety": "proved_by_exact_lower_bounds_and_checked_against_all_global_risks",
            "timing_scope": "closed_form_star_catalog_on_this_machine",
            "not_established": [
                "generic_kernel_runtime_reduction",
                "clinical_runtime_reduction",
                "superiority_of_sparse_priors",
                "superiority_over_family_specific_closed_form_comparators",
            ],
        },
    }
    RESULTS.mkdir(parents=True, exist_ok=True)
    result_path = RESULTS / "synthetic_screening.json"
    result_path.write_text(
        json.dumps(serializable(payload), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    manifest = {
        "result": str(result_path.relative_to(ROOT)),
        "result_sha256": sha256(result_path),
        "script": Path(__file__).name,
        "script_sha256": sha256(Path(__file__)),
    }
    (RESULTS / "synthetic_manifest.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            {
                "status": payload["status"],
                "candidates": len(candidates),
                "strictly_better_candidates": len(better),
                "strategies": {
                    name: {
                        "eliminated": result["eliminated"],
                        "false_eliminations": result["false_eliminations"],
                        "median_time_ratio_vs_no_screening": result[
                            "median_time_ratio_vs_no_screening"
                        ],
                    }
                    for name, result in results.items()
                },
            },
            indent=2,
            sort_keys=True,
            ensure_ascii=False,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
