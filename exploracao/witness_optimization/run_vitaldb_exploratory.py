#!/usr/bin/env python3
"""Análise exploratória de perfis e triagem no catálogo VitalDB já revelado.

Esta rotina não altera os artefatos confirmatórios. Todos os resultados são
gravados sob ``witness_optimization`` e rotulados como exploratórios.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as F
from pathlib import Path
from typing import Any, Iterable, Mapping, Sequence

from analysis_core import LongitudinalRecord, build_kernel, valid_allocations
from data_pipeline import disjoint_blocks, load_stage_records, sha256
from exact_vertex_repair import solve_kernel_exact_exploratory
from pom_audit.general_kernel import dual_bayes_certificate
from pom_audit.screening import exact_obstruction_profile


ROOT = Path(__file__).resolve().parent
REPOSITORY = ROOT.parent
VITALDB = REPOSITORY / "vitaldb"
RESULTS = ROOT / "results"
CACHE = ROOT / "cache" / "vitaldb_catalog"
PROFILE_PATH = RESULTS / "vitaldb_selected_profiles.json"
CATALOG_PATH = RESULTS / "vitaldb_exhaustive_catalog.json"
SCREENING_PATH = RESULTS / "vitaldb_screening.json"


_BLOCKS: tuple[tuple[LongitudinalRecord, ...], ...] = ()
_BANKS: tuple[dict[str, tuple[tuple[F, ...], ...]], ...] = ()
_CATALOG_INPUT_DIGEST = ""


def exact_text(value: F) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def serialize(value: Any) -> Any:
    if isinstance(value, F):
        return exact_text(value)
    if isinstance(value, dict):
        return {str(key): serialize(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [serialize(item) for item in value]
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    raise TypeError(type(value))


def allocation_name(allocation: Sequence[int]) -> str:
    return "-".join(str(int(value)) for value in allocation)


def unique_priors(priors: Iterable[Sequence[F]]) -> tuple[tuple[F, ...], ...]:
    return tuple(sorted(set(tuple(prior) for prior in priors)))


def extend_prior(
    subset: Sequence[int],
    local_prior: Sequence[F],
    histories: int = 8,
) -> tuple[F, ...]:
    if len(subset) != len(local_prior):
        raise ValueError("prior local incompatível com a testemunha")
    prior = [F(0)] * histories
    for index, mass in zip(subset, local_prior):
        prior[int(index)] = mass
    if sum(prior, F(0)) != 1:
        raise ArithmeticError("prior estendido não soma um")
    return tuple(prior)


def load_confirmation_blocks() -> tuple[tuple[LongitudinalRecord, ...], ...]:
    config = json.loads((VITALDB / "config" / "metadata_protocol.json").read_text(encoding="utf-8"))
    records, _ = load_stage_records("confirmation")
    blocks, _ = disjoint_blocks(
        records,
        config["split"]["block_order_salt"],
        config["primary_comparison"]["confirmation_block_size"],
    )
    return tuple(tuple(block) for block in blocks)


def selected_allocations() -> dict[str, tuple[int, ...]]:
    selected = json.loads(
        (VITALDB / "results" / "selected_representations.json").read_text(encoding="utf-8")
    )
    names = ("uniform", "guided", "random_baseline")
    return {name: tuple(int(value) for value in selected[name]) for name in names}


def certificate_path(allocation: Sequence[int]) -> Path:
    return VITALDB / "private" / "confirmation_certificates" / (
        f"allocation_{allocation_name(allocation)}.json"
    )


def compute_selected_profiles() -> dict[str, Any]:
    allocations = selected_allocations()
    protocol_hash = sha256(VITALDB / "results" / "protocol_manifest.json")
    started = time.perf_counter()
    representations: dict[str, Any] = {}
    for name, allocation in allocations.items():
        payload = json.loads(certificate_path(allocation).read_text(encoding="utf-8"))
        blocks: list[dict[str, Any]] = []
        for block_index, block in enumerate(payload["blocks"]):
            kernel = [[F(value) for value in row] for row in block["kernel"]]
            targets = [F(value) for value in block["targets"]]
            scales = [F(value) for value in block["scales"]]
            before = time.perf_counter()
            profile = exact_obstruction_profile(kernel, targets, scales)
            elapsed = time.perf_counter() - before
            blocks.append(
                {
                    "block_index": block_index,
                    "global_risk": profile["global_risk"],
                    "pair_risk": profile["rows"][1]["risk"],
                    "triple_risk": profile["rows"][2]["risk"],
                    "collective_excess": profile["global_risk"] - profile["rows"][1]["risk"],
                    "critical_order": profile["critical_order"],
                    "solver_calls": profile["solver_calls"],
                    "seconds": elapsed,
                    "rows": [
                        {
                            "order": row["order"],
                            "risk": row["risk"],
                            "witness": row["witness"],
                            "witness_prior": row["witness_prior"],
                        }
                        for row in profile["rows"]
                    ],
                }
            )
            print(
                f"[profile:{name}] bloco {block_index + 1}/39 "
                f"ordem={profile['critical_order']} tempo={elapsed:.3f}s",
                flush=True,
            )
        representations[name] = {
            "allocation": allocation,
            "blocks": blocks,
            "summary": summarize_profiles(blocks),
        }
    output = {
        "status": "exploratory_profiles_complete",
        "classification": "exploratory_reanalysis_of_revealed_confirmation_data",
        "protocol_manifest_sha256": protocol_hash,
        "selected_representations_sha256": sha256(
            VITALDB / "results" / "selected_representations.json"
        ),
        "profile_construction_seconds": time.perf_counter() - started,
        "representations": representations,
    }
    RESULTS.mkdir(parents=True, exist_ok=True)
    PROFILE_PATH.write_text(
        json.dumps(serialize(output), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    return output


def summarize_profiles(blocks: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    global_risks = [F(block["global_risk"]) for block in blocks]
    pair_risks = [F(block["pair_risk"]) for block in blocks]
    excesses = [F(block["collective_excess"]) for block in blocks]
    orders = [int(block["critical_order"]) for block in blocks]
    return {
        "blocks": len(blocks),
        "collective_excess_positive_blocks": sum(value > 0 for value in excesses),
        "collective_excess_zero_blocks": sum(value == 0 for value in excesses),
        "mean_global_risk": sum(global_risks, F(0)) / len(blocks),
        "mean_pair_risk": sum(pair_risks, F(0)) / len(blocks),
        "mean_collective_excess": sum(excesses, F(0)) / len(blocks),
        "maximum_collective_excess": max(excesses),
        "critical_order_counts": {
            str(order): orders.count(order) for order in sorted(set(orders))
        },
    }


def read_profiles() -> dict[str, Any]:
    if not PROFILE_PATH.is_file():
        return compute_selected_profiles()
    return json.loads(PROFILE_PATH.read_text(encoding="utf-8"))


def build_block_banks(profile_payload: Mapping[str, Any]) -> tuple[dict[str, tuple[tuple[F, ...], ...]], ...]:
    representations = profile_payload["representations"]
    names = ("uniform", "guided", "random_baseline")
    existing_certificates = {
        name: json.loads(
            certificate_path(
                tuple(int(value) for value in representations[name]["allocation"])
            ).read_text(encoding="utf-8")
        )
        for name in names
    }
    output: list[dict[str, tuple[tuple[F, ...], ...]]] = []
    for block_index in range(39):
        globals_: list[tuple[F, ...]] = []
        pairs: list[tuple[F, ...]] = []
        triples: list[tuple[F, ...]] = []
        for name in names:
            block = representations[name]["blocks"][block_index]
            rows = block["rows"]
            pair = rows[1]
            triple = rows[2]
            stored_certificate = existing_certificates[name]["blocks"][block_index][
                "certificate"
            ]
            if not stored_certificate["optimal"] or F(stored_certificate["gap"]) != 0:
                raise ArithmeticError("certificado global preexistente não é exato")
            globals_.append(
                tuple(F(value) for value in stored_certificate["dual"]["prior"])
            )
            pairs.append(
                extend_prior(pair["witness"], [F(value) for value in pair["witness_prior"]])
            )
            triples.append(
                extend_prior(triple["witness"], [F(value) for value in triple["witness_prior"]])
            )
        global_bank = unique_priors(globals_)
        pair_bank = unique_priors(pairs)
        up_to_three = unique_priors((*pairs, *triples))
        output.append(
            {
                "one_global": (globals_[-1],),
                "global_bank": global_bank,
                "pair_witness_bank": pair_bank,
                "order_three_witness_bank": up_to_three,
                "combined_bank": unique_priors((*global_bank, *up_to_three)),
            }
        )
    return tuple(output)


def catalog_input_digest(
    blocks: Sequence[Sequence[LongitudinalRecord]],
    scale: F = F(1, 20),
) -> str:
    """Resume canonicamente todos os dados ordenados que definem o catálogo."""

    payload = {
        "schema": "ordered_longitudinal_blocks_v1",
        "scale": exact_text(scale),
        "blocks": [
            [
                {
                    "subjectid": str(record.subjectid),
                    "caseid": str(record.caseid),
                    "minutes": [
                        None if value is None else exact_text(F(value))
                        for value in record.minutes
                    ],
                    "target": exact_text(F(record.target)),
                    "coverage": exact_text(F(record.coverage)),
                }
                for record in block
            ]
            for block in blocks
        ],
    }
    encoded = json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def catalog_block_certificate(result: Mapping[str, Any]) -> dict[str, Any]:
    """Extrai o certificado racional suficiente para reverificar um bloco."""

    certificate = {
        "lower": F(result["lower"]),
        "upper": F(result["upper"]),
        "gap": F(result["gap"]),
        "decoder": [F(value) for value in result["decoder"]],
        "prior": [F(value) for value in result["prior"]],
        "signed": [
            [F(value) for value in row]
            for row in result["signed"]
        ],
        "optimal": bool(result["optimal"]),
        "method": str(result["method"]),
    }
    if not certificate["optimal"] or certificate["gap"] != 0:
        raise ArithmeticError("resultado de catálogo sem certificado exato")
    if certificate["lower"] != certificate["upper"]:
        raise ArithmeticError("limites certificados do catálogo não coincidem")
    return certificate


def initialize_catalog_worker(
    blocks: tuple[tuple[LongitudinalRecord, ...], ...],
    input_digest: str,
) -> None:
    global _BLOCKS, _CATALOG_INPUT_DIGEST
    _BLOCKS = blocks
    _CATALOG_INPUT_DIGEST = input_digest


def evaluate_catalog_worker(allocation: tuple[int, ...]) -> dict[str, Any]:
    started = time.perf_counter()
    risks: list[F] = []
    methods: list[str] = []
    certificates: list[dict[str, Any]] = []
    for block_index, block in enumerate(_BLOCKS):
        try:
            kernel, _ = build_kernel(block, allocation)
            targets = [record.target for record in block]
            scales = [F(1, 20)] * len(block)
            result = solve_kernel_exact_exploratory(kernel, targets, scales)
        except Exception as error:
            raise ArithmeticError(
                f"allocation={allocation_name(allocation)} block={block_index}: {error}"
            ) from error
        certificate = catalog_block_certificate(result)
        risks.append(certificate["lower"])
        methods.append(certificate["method"])
        certificates.append(certificate)
    return {
        "cache_schema": CATALOG_CACHE_SCHEMA,
        "code_fingerprint": CATALOG_CODE_FINGERPRINT,
        "input_digest": _CATALOG_INPUT_DIGEST,
        "allocation": allocation,
        "block_risks": risks,
        "block_methods": methods,
        "block_certificates": certificates,
        "joint_vertex_repairs": sum(
            method == "exploratory_active_exact_primal_dual_vertex"
            for method in methods
        ),
        "mean_risk": sum(risks, F(0)) / len(risks),
        "max_risk": max(risks),
        "evaluation_seconds": time.perf_counter() - started,
    }


def catalog_code_fingerprint() -> str:
    """Identifica somente o caminho computacional que produz o catálogo."""

    import inspect

    paths = (
        ROOT / "exact_vertex_repair.py",
        VITALDB / "analysis_core.py",
        REPOSITORY / "pom_clinical_audit" / "src" / "pom_audit" / "finite_solver.py",
        REPOSITORY / "pom_clinical_audit" / "src" / "pom_audit" / "general_kernel.py",
    )
    digest = hashlib.sha256()
    for function in (
        catalog_input_digest,
        catalog_block_certificate,
        evaluate_catalog_worker,
    ):
        digest.update(inspect.getsource(function).encode("utf-8"))
        digest.update(b"\0")
    for path in paths:
        digest.update(str(path.relative_to(REPOSITORY)).encode("utf-8"))
        digest.update(b"\0")
        digest.update(path.read_bytes())
        digest.update(b"\0")
    return digest.hexdigest()


CATALOG_CACHE_SCHEMA = "exact_minimax_catalog_with_input_digest_and_certificates_v1"
CATALOG_CODE_FINGERPRINT = catalog_code_fingerprint()


def cache_path(allocation: Sequence[int]) -> Path:
    return CACHE / f"allocation_{allocation_name(allocation)}.json"


def read_catalog_cache(
    allocation: tuple[int, ...],
    input_digest: str,
    expected_blocks: int,
) -> dict[str, Any] | None:
    path = cache_path(allocation)
    if not path.is_file():
        return None
    payload = json.loads(path.read_text(encoding="utf-8"))
    if (
        payload.get("cache_schema") != CATALOG_CACHE_SCHEMA
        or payload.get("code_fingerprint") != CATALOG_CODE_FINGERPRINT
        or payload.get("input_digest") != input_digest
        or tuple(payload.get("allocation", [])) != allocation
        or len(payload.get("block_risks", [])) != expected_blocks
        or len(payload.get("block_methods", [])) != expected_blocks
        or len(payload.get("block_certificates", [])) != expected_blocks
    ):
        return None
    try:
        block_certificates = [
            catalog_block_certificate(certificate)
            for certificate in payload["block_certificates"]
        ]
        block_risks = [F(value) for value in payload["block_risks"]]
    except (KeyError, TypeError, ValueError, ArithmeticError, ZeroDivisionError):
        return None
    if block_risks != [certificate["lower"] for certificate in block_certificates]:
        return None
    return {
        "cache_schema": payload["cache_schema"],
        "code_fingerprint": payload["code_fingerprint"],
        "input_digest": payload["input_digest"],
        "allocation": allocation,
        "block_risks": block_risks,
        "block_methods": [str(value) for value in payload["block_methods"]],
        "block_certificates": block_certificates,
        "joint_vertex_repairs": int(payload["joint_vertex_repairs"]),
        "mean_risk": F(payload["mean_risk"]),
        "max_risk": F(payload["max_risk"]),
        "evaluation_seconds": float(payload["evaluation_seconds"]),
    }


def write_catalog_cache(result: Mapping[str, Any]) -> None:
    CACHE.mkdir(parents=True, exist_ok=True)
    cache_path(result["allocation"]).write_text(
        json.dumps(serialize(dict(result)), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )


def compute_exhaustive_catalog(blocks: tuple[tuple[LongitudinalRecord, ...], ...], workers: int) -> dict[str, Any]:
    allocations = tuple(valid_allocations())
    input_digest = catalog_input_digest(blocks)
    expected_blocks = len(blocks)
    results: dict[tuple[int, ...], dict[str, Any]] = {}
    pending: list[tuple[int, ...]] = []
    for allocation in allocations:
        cached = read_catalog_cache(allocation, input_digest, expected_blocks)
        if cached is None:
            pending.append(allocation)
        else:
            results[allocation] = cached
    print(f"[catalog] cache={len(results)} pendentes={len(pending)}", flush=True)
    wall_started = time.perf_counter()
    if pending:
        with ProcessPoolExecutor(
            max_workers=workers,
            initializer=initialize_catalog_worker,
            initargs=(blocks, input_digest),
        ) as executor:
            futures = {executor.submit(evaluate_catalog_worker, allocation): allocation for allocation in pending}
            for completed, future in enumerate(as_completed(futures), 1):
                result = future.result()
                allocation = tuple(result["allocation"])
                results[allocation] = result
                write_catalog_cache(result)
                if completed % 25 == 0 or completed == len(pending):
                    print(
                        f"[catalog] {completed}/{len(pending)} novos; "
                        f"risco={float(result['mean_risk']):.6f}",
                        flush=True,
                    )
    ordered = [results[allocation] for allocation in allocations]
    best = min(ordered, key=lambda row: (row["mean_risk"], row["allocation"]))
    method_counts: dict[str, int] = {}
    for row in ordered:
        for method in row["block_methods"]:
            method_counts[method] = method_counts.get(method, 0) + 1
    output = {
        "status": "exploratory_exhaustive_catalog_complete",
        "classification": "exploratory_reanalysis_of_revealed_confirmation_data",
        "allocations": len(ordered),
        "blocks_per_allocation": 39,
        "certified_block_problems": len(ordered) * 39,
        "cache_schema": CATALOG_CACHE_SCHEMA,
        "code_fingerprint": CATALOG_CODE_FINGERPRINT,
        "input_digest": input_digest,
        "solver_method_counts": dict(sorted(method_counts.items())),
        "joint_vertex_repairs": sum(row["joint_vertex_repairs"] for row in ordered),
        "allocations_requiring_joint_vertex_repair": sum(
            row["joint_vertex_repairs"] > 0 for row in ordered
        ),
        "best": best,
        "serial_equivalent_evaluation_seconds": sum(
            float(row["evaluation_seconds"]) for row in ordered
        ),
        "current_run_wall_seconds": time.perf_counter() - wall_started,
        "entries": ordered,
    }
    RESULTS.mkdir(parents=True, exist_ok=True)
    CATALOG_PATH.write_text(
        json.dumps(serialize(output), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    return output


def read_catalog(blocks: tuple[tuple[LongitudinalRecord, ...], ...], workers: int) -> dict[str, Any]:
    input_digest = catalog_input_digest(blocks)
    if CATALOG_PATH.is_file():
        payload = json.loads(CATALOG_PATH.read_text(encoding="utf-8"))
        if (
            payload.get("cache_schema") == CATALOG_CACHE_SCHEMA
            and payload.get("code_fingerprint") == CATALOG_CODE_FINGERPRINT
            and payload.get("input_digest") == input_digest
            and payload.get("allocations") == 1107
            and payload.get("certified_block_problems") == 1107 * 39
        ):
            return payload
    return compute_exhaustive_catalog(blocks, workers)


def initialize_screening_worker(
    blocks: tuple[tuple[LongitudinalRecord, ...], ...],
    banks: tuple[dict[str, tuple[tuple[F, ...], ...]], ...],
) -> None:
    global _BLOCKS, _BANKS
    _BLOCKS = blocks
    _BANKS = banks


def screening_worker(allocation: tuple[int, ...]) -> dict[str, Any]:
    method_totals = {name: F(0) for name in _BANKS[0]}
    method_dual_seconds = {name: 0.0 for name in _BANKS[0]}
    kernel_construction_seconds = 0.0
    for block, banks in zip(_BLOCKS, _BANKS):
        before = time.perf_counter()
        kernel, _ = build_kernel(block, allocation)
        targets = [record.target for record in block]
        scales = [F(1, 20)] * len(block)
        kernel_construction_seconds += time.perf_counter() - before
        for name, bank in banks.items():
            before = time.perf_counter()
            method_totals[name] += max(
                dual_bayes_certificate(kernel, targets, prior, scales)["value"]
                for prior in bank
            )
            method_dual_seconds[name] += time.perf_counter() - before
    return {
        "allocation": allocation,
        "mean_lower_bounds": {
            name: total / len(_BLOCKS) for name, total in method_totals.items()
        },
        "kernel_construction_seconds": kernel_construction_seconds,
        "method_dual_seconds": method_dual_seconds,
    }


def compute_screening(
    blocks: tuple[tuple[LongitudinalRecord, ...], ...],
    profile_payload: Mapping[str, Any],
    catalog_payload: Mapping[str, Any],
    workers: int,
) -> dict[str, Any]:
    banks = build_block_banks(profile_payload)
    catalog_rows = {
        tuple(row["allocation"]): row for row in catalog_payload["entries"]
    }
    selected = selected_allocations()
    incumbent_allocation = selected["random_baseline"]
    incumbent = F(catalog_rows[incumbent_allocation]["mean_risk"])
    allocations = tuple(sorted(catalog_rows))
    started = time.perf_counter()
    screened: dict[tuple[int, ...], dict[str, Any]] = {}
    with ProcessPoolExecutor(
        max_workers=workers,
        initializer=initialize_screening_worker,
        initargs=(blocks, banks),
    ) as executor:
        futures = {executor.submit(screening_worker, allocation): allocation for allocation in allocations}
        for completed, future in enumerate(as_completed(futures), 1):
            result = future.result()
            screened[tuple(result["allocation"])] = result
            if completed % 25 == 0 or completed == len(allocations):
                print(f"[screening] {completed}/{len(allocations)}", flush=True)
    methods: dict[str, Any] = {}
    profile_seconds = float(profile_payload["profile_construction_seconds"])
    for method in banks[0]:
        eliminated = [
            allocation
            for allocation in allocations
            if F(screened[allocation]["mean_lower_bounds"][method]) >= incumbent
        ]
        survivors = [allocation for allocation in allocations if allocation not in set(eliminated)]
        better = [
            allocation
            for allocation in allocations
            if F(catalog_rows[allocation]["mean_risk"]) < incumbent
        ]
        false_eliminations = sorted(set(eliminated) & set(better))
        best_survivor = min(
            survivors,
            key=lambda allocation: (F(catalog_rows[allocation]["mean_risk"]), allocation),
        )
        kernel_seconds = sum(
            float(screened[allocation]["kernel_construction_seconds"])
            for allocation in allocations
        )
        dual_seconds = sum(
            float(screened[allocation]["method_dual_seconds"][method])
            for allocation in allocations
        )
        screening_seconds = kernel_seconds + dual_seconds
        survivor_seconds = sum(
            float(catalog_rows[allocation]["evaluation_seconds"])
            for allocation in survivors
        )
        construction_seconds = 0.0 if method in {"one_global", "global_bank"} else profile_seconds
        total_seconds = construction_seconds + screening_seconds + survivor_seconds
        methods[method] = {
            "eliminated": len(eliminated),
            "remaining": len(survivors),
            "false_eliminations": len(false_eliminations),
            "better_than_incumbent_preserved": len(better) - len(false_eliminations),
            "best_survivor": best_survivor,
            "best_survivor_risk": F(catalog_rows[best_survivor]["mean_risk"]),
            "kernel_construction_seconds": kernel_seconds,
            "dual_evaluation_seconds": dual_seconds,
            "screening_seconds": screening_seconds,
            "bank_construction_seconds": construction_seconds,
            "survivor_global_evaluation_seconds": survivor_seconds,
            "serial_equivalent_total_seconds": total_seconds,
        }
    baseline = float(catalog_payload["serial_equivalent_evaluation_seconds"])
    for result in methods.values():
        result["time_ratio_vs_exhaustive"] = result["serial_equivalent_total_seconds"] / baseline
        result["time_saved_fraction"] = 1 - result["time_ratio_vs_exhaustive"]
    output = {
        "status": "exploratory_screening_complete",
        "classification": "exploratory_reanalysis_of_revealed_confirmation_data",
        "incumbent": {
            "allocation": incumbent_allocation,
            "mean_risk": incumbent,
            "source": "previously_selected_random_baseline",
        },
        "exhaustive_best": catalog_payload["best"],
        "exhaustive_serial_equivalent_seconds": baseline,
        "profile_construction_seconds": profile_seconds,
        "current_run_wall_seconds": time.perf_counter() - started,
        "methods": methods,
        "candidate_audit": [
            {
                "allocation": allocation,
                "exact_mean_risk": F(catalog_rows[allocation]["mean_risk"]),
                "strictly_better_than_incumbent": (
                    F(catalog_rows[allocation]["mean_risk"]) < incumbent
                ),
                "mean_lower_bounds": screened[allocation]["mean_lower_bounds"],
                "discarded_by": [
                    method
                    for method in banks[0]
                    if F(screened[allocation]["mean_lower_bounds"][method]) >= incumbent
                ],
            }
            for allocation in allocations
        ],
        "interpretation_boundary": {
            "all_confirmation_values_already_revealed": True,
            "new_analysis_is_confirmatory": False,
            "timing_definition": "measured_screening_plus_measured_profile_construction_plus_reference_global_times_for_survivors",
            "independent_confirmation_required_for_new_claim": True,
        },
    }
    RESULTS.mkdir(parents=True, exist_ok=True)
    SCREENING_PATH.write_text(
        json.dumps(serialize(output), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    return output


def write_manifest() -> None:
    paths = [path for path in (PROFILE_PATH, CATALOG_PATH, SCREENING_PATH) if path.is_file()]
    code_paths = (
        Path(__file__),
        ROOT / "exact_vertex_repair.py",
        ROOT / "run_core_certificates.py",
        ROOT / "run_synthetic_screening.py",
        REPOSITORY / "pom_clinical_audit" / "src" / "pom_audit" / "screening.py",
        REPOSITORY / "pom_clinical_audit" / "src" / "pom_audit" / "general_kernel.py",
        REPOSITORY / "pom_clinical_audit" / "src" / "pom_audit" / "finite_solver.py",
        VITALDB / "analysis_core.py",
        VITALDB / "data_pipeline.py",
    )
    source_paths = (
        VITALDB / "results" / "protocol_manifest.json",
        VITALDB / "results" / "selected_representations.json",
        VITALDB / "config" / "metadata_protocol.json",
    )
    manifest = {
        "status": "exploratory_artifacts_hashed",
        "catalog_code_fingerprint": CATALOG_CODE_FINGERPRINT,
        "files_sha256": {str(path.relative_to(ROOT)): sha256(path) for path in paths},
        "code_sha256": {
            str(path.relative_to(REPOSITORY)): sha256(path) for path in code_paths
        },
        "source_metadata_sha256": {
            str(path.relative_to(REPOSITORY)): sha256(path) for path in source_paths
        },
    }
    (RESULTS / "vitaldb_exploratory_manifest.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )


def parser() -> argparse.ArgumentParser:
    command = argparse.ArgumentParser()
    command.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 1))
    command.add_argument(
        "--stage",
        choices=("profiles", "catalog", "screening", "all"),
        default="all",
    )
    return command


def main() -> int:
    args = parser().parse_args()
    if args.workers < 1 or args.workers > 16:
        raise ValueError("workers deve estar entre 1 e 16")
    blocks = load_confirmation_blocks()
    if len(blocks) != 39 or any(len(block) != 8 for block in blocks):
        raise ArithmeticError("a coorte revelada não possui os 39 blocos esperados")
    profile_payload: Mapping[str, Any] | None = None
    catalog_payload: Mapping[str, Any] | None = None
    if args.stage in {"profiles", "all", "screening"}:
        profile_payload = read_profiles()
    if args.stage in {"catalog", "all", "screening"}:
        catalog_payload = read_catalog(blocks, args.workers)
    if args.stage in {"screening", "all"}:
        if profile_payload is None or catalog_payload is None:
            raise ArithmeticError("triagem requer perfis e catálogo")
        output = compute_screening(blocks, profile_payload, catalog_payload, args.workers)
        print(
            json.dumps(
                serialize(
                    {
                        "status": output["status"],
                        "incumbent": output["incumbent"],
                        "exhaustive_best": {
                            "allocation": output["exhaustive_best"]["allocation"],
                            "mean_risk": output["exhaustive_best"]["mean_risk"],
                        },
                        "exhaustive_serial_equivalent_seconds": output[
                            "exhaustive_serial_equivalent_seconds"
                        ],
                        "methods": output["methods"],
                    }
                ),
                indent=2,
                sort_keys=True,
                ensure_ascii=False,
            )
        )
    write_manifest()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
