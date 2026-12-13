"""Busca de representações e ablações com contabilização explícita."""

from __future__ import annotations

import random
import time
from fractions import Fraction as F
from statistics import mean
from typing import Any, Iterable

from .data import PatientRecord
from .minimax import inclusion_minimal_witness, risk_block, solve_kernel
from .models import ridge_validation_mae
from .representations import (
    Channel,
    RepresentationConfig,
    build_kernel,
    clinical_reference_config,
    conventional_config,
    representation_library,
)


def _mean_risk(
    blocks: tuple[tuple[PatientRecord, ...], ...],
    config: RepresentationConfig,
    channel: Channel,
    cache: dict[tuple[str, int], dict[str, Any]],
) -> tuple[float, float, int, float]:
    lower = []
    upper = []
    calls = 0
    seconds = 0.0
    for block_index, block in enumerate(blocks):
        key = (config.identifier, block_index)
        if key not in cache:
            cache[key] = risk_block(block, config, channel)
            calls += 1
            seconds += cache[key]["solver_seconds"]
        result = cache[key]["raw"]
        lower.append(float(result["lower"]))
        upper.append(float(result["upper"]))
    return mean(lower), mean(upper), calls, seconds


def _selection_result(
    group: str,
    strategy: str,
    selected: RepresentationConfig,
    score: tuple[float, float],
    full_evaluations: int,
    auxiliary_solver_calls: int,
    solver_seconds: float,
    evaluated: list[str],
) -> dict[str, Any]:
    return {
        "group": group,
        "strategy": strategy,
        "selected_configuration": selected.identifier,
        "pairs": [list(pair) for pair in selected.pairs],
        "development_mean_lower": score[0],
        "development_mean_upper": score[1],
        "full_configuration_evaluations": full_evaluations,
        "auxiliary_solver_calls": auxiliary_solver_calls,
        "solver_seconds": solver_seconds,
        "evaluated_configurations": evaluated,
    }


def _bayes_lower_bound(kernel: list[list[F]], targets: list[F], prior: list[F]) -> F:
    output = F(0)
    for column in range(len(kernel[0])):
        weighted = sorted(
            (targets[index], prior[index] * kernel[index][column])
            for index in range(len(targets))
            if prior[index] * kernel[index][column] > 0
        )
        total = sum((weight for _, weight in weighted), F(0))
        if total == 0:
            continue
        cumulative = F(0)
        center = weighted[-1][0]
        for target, weight in weighted:
            cumulative += weight
            if 2 * cumulative >= total:
                center = target
                break
        output += sum(weight * abs(target - center) for target, weight in weighted)
    return output


def run_searches(
    train: tuple[PatientRecord, ...],
    validation: tuple[PatientRecord, ...],
    blocks: tuple[tuple[PatientRecord, ...], ...],
    channel: Channel,
    seed: int,
    budget: int = 12,
) -> tuple[dict[str, dict[str, Any]], dict[str, RepresentationConfig]]:
    if not blocks:
        raise ValueError("nenhum bloco de desenvolvimento")
    library = list(representation_library())
    conventional = conventional_config()
    clinical = clinical_reference_config()
    by_layout = {config.pairs: config for config in library}
    candidates = [config for config in library if config.pairs != conventional.pairs]
    cache: dict[tuple[str, int], dict[str, Any]] = {}
    reports: dict[str, dict[str, Any]] = {}
    selections: dict[str, RepresentationConfig] = {}

    for group, config, strategy in (
        ("G0", conventional, "fixed_conventional"),
        ("G1", clinical, "fixed_domain_reference"),
    ):
        lower, upper, calls, seconds = _mean_risk(blocks, config, channel, cache)
        reports[group] = _selection_result(group, strategy, config, (lower, upper), calls, 0, seconds, [config.identifier])
        selections[group] = config

    rng = random.Random(seed)
    random_candidates = rng.sample(candidates, min(budget, len(candidates)))
    random_scores = []
    calls = 0
    seconds = 0.0
    for config in random_candidates:
        lower, upper, new_calls, new_seconds = _mean_risk(blocks, config, channel, cache)
        random_scores.append((upper, lower, config))
        calls += new_calls
        seconds += new_seconds
    _, _, selected = min(random_scores, key=lambda item: (item[0], item[1], item[2].identifier))
    score = _mean_risk(blocks, selected, channel, cache)[:2]
    reports["G2"] = _selection_result("G2", "random_search", selected, score, len(random_candidates), 0, seconds, [x.identifier for x in random_candidates])
    selections["G2"] = selected

    model_scores = []
    started = time.perf_counter()
    for config in library:
        score_mae, alpha = ridge_validation_mae(train, validation, config, channel)
        model_scores.append((score_mae, alpha, config))
    elapsed = time.perf_counter() - started
    mae, alpha, selected = min(model_scores, key=lambda item: (item[0], item[1], item[2].identifier))
    score = _mean_risk(blocks, selected, channel, cache)[:2]
    reports["G3"] = _selection_result("G3", f"ridge_validation_mae_alpha_{alpha}", selected, score, len(library), 0, elapsed, [x[2].identifier for x in model_scores])
    reports["G3"]["validation_mae"] = mae
    selections["G3"] = selected

    fixed_order = candidates[: min(budget, len(candidates))]
    direct_scores = []
    calls = 0
    seconds = 0.0
    for config in fixed_order:
        lower, upper, new_calls, new_seconds = _mean_risk(blocks, config, channel, cache)
        direct_scores.append((upper, lower, config))
        calls += new_calls
        seconds += new_seconds
    _, _, selected = min(direct_scores, key=lambda item: (item[0], item[1], item[2].identifier))
    score = _mean_risk(blocks, selected, channel, cache)[:2]
    reports["G4"] = _selection_result("G4", "direct_minimax_fixed_order", selected, score, len(fixed_order), 0, seconds, [x.identifier for x in fixed_order])
    selections["G4"] = selected

    baseline_evaluations = [risk_block(block, conventional, channel) for block in blocks]
    witnesses = [inclusion_minimal_witness(evaluation)["indices"] for evaluation in baseline_evaluations]
    witness_scores = []
    auxiliary_calls = 0
    auxiliary_seconds = 0.0
    for config in candidates:
        values = []
        for block, indices in zip(blocks, witnesses):
            subset = tuple(block[index] for index in indices)
            evaluation = risk_block(subset, config, channel)
            values.append(float(evaluation["raw"]["upper"]))
            auxiliary_calls += 1
            auxiliary_seconds += evaluation["solver_seconds"]
        witness_scores.append((mean(values), config))
    prioritized = [config for _, config in sorted(witness_scores, key=lambda item: (item[0], item[1].identifier))[: min(budget, len(candidates))]]
    global_scores = []
    full_calls = 0
    full_seconds = 0.0
    for config in prioritized:
        lower, upper, calls, seconds = _mean_risk(blocks, config, channel, cache)
        global_scores.append((upper, lower, config))
        full_calls += calls
        full_seconds += seconds
    _, _, selected = min(global_scores, key=lambda item: (item[0], item[1], item[2].identifier))
    score = _mean_risk(blocks, selected, channel, cache)[:2]
    reports["G5"] = _selection_result("G5", "witness_prioritized_minimax", selected, score, len(prioritized), auxiliary_calls, auxiliary_seconds + full_seconds, [x.identifier for x in prioritized])
    reports["G5"]["witness_sizes"] = [len(witness) for witness in witnesses]
    reports["G5"]["full_solver_calls_not_cached"] = full_calls
    selections["G5"] = selected

    random_subsets = []
    for block, witness in zip(blocks, witnesses):
        size = len(witness)
        random_subsets.append(sorted(rng.sample(range(len(block)), size)))
    random_subset_scores = []
    auxiliary_calls = 0
    auxiliary_seconds = 0.0
    for config in candidates:
        values = []
        for block, indices in zip(blocks, random_subsets):
            evaluation = risk_block(tuple(block[index] for index in indices), config, channel)
            values.append(float(evaluation["raw"]["upper"]))
            auxiliary_calls += 1
            auxiliary_seconds += evaluation["solver_seconds"]
        random_subset_scores.append((mean(values), config))
    prioritized = [config for _, config in sorted(random_subset_scores, key=lambda item: (item[0], item[1].identifier))[: min(budget, len(candidates))]]
    global_scores = []
    for config in prioritized:
        lower, upper, _, _ = _mean_risk(blocks, config, channel, cache)
        global_scores.append((upper, lower, config))
    _, _, selected = min(global_scores, key=lambda item: (item[0], item[1], item[2].identifier))
    score = _mean_risk(blocks, selected, channel, cache)[:2]
    reports["G6"] = _selection_result("G6", "random_subfamilies_matched_size", selected, score, len(prioritized), auxiliary_calls, auxiliary_seconds, [x.identifier for x in prioritized])
    reports["G6"]["subfamily_sizes"] = [len(indices) for indices in random_subsets]
    selections["G6"] = selected

    dual_scores = []
    for config in candidates:
        values = []
        for block, baseline in zip(blocks, baseline_evaluations):
            kernel, _, _ = build_kernel(block, config, channel)
            prior = baseline["raw"].get("prior", [F(1, len(block))] * len(block))
            values.append(float(_bayes_lower_bound(kernel, [record.target for record in block], prior)))
        dual_scores.append((mean(values), config))
    prioritized = [config for _, config in sorted(dual_scores, key=lambda item: (item[0], item[1].identifier))[: min(budget, len(candidates))]]
    global_scores = []
    for config in prioritized:
        lower, upper, _, _ = _mean_risk(blocks, config, channel, cache)
        global_scores.append((upper, lower, config))
    _, _, selected = min(global_scores, key=lambda item: (item[0], item[1], item[2].identifier))
    score = _mean_risk(blocks, selected, channel, cache)[:2]
    reports["G7"] = _selection_result("G7", "fixed_dual_prior_priority", selected, score, len(prioritized), 0, 0.0, [x.identifier for x in prioritized])
    selections["G7"] = selected

    exhaustive_scores = []
    calls = 0
    seconds = 0.0
    for config in library:
        lower, upper, new_calls, new_seconds = _mean_risk(blocks, config, channel, cache)
        exhaustive_scores.append((upper, lower, config))
        calls += new_calls
        seconds += new_seconds
    _, _, selected = min(exhaustive_scores, key=lambda item: (item[0], item[1], item[2].identifier))
    score = _mean_risk(blocks, selected, channel, cache)[:2]
    reports["G8"] = _selection_result("G8", "exhaustive_minimax_reference", selected, score, len(library), 0, seconds, [x[2].identifier for x in exhaustive_scores])
    reports["G8"]["full_solver_calls_not_cached"] = calls
    selections["G8"] = selected

    return reports, selections
