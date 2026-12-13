#!/usr/bin/env python3
"""Executa a busca pré-especificada somente na partição de desenvolvimento."""

from __future__ import annotations

import argparse
import json
import os
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from statistics import median
from typing import Any, Sequence

from analysis_core import (
    LongitudinalRecord,
    coverage_weighted_allocation,
    evaluate_block,
)
from candidate_search import guided_search, random_catalog
from data_pipeline import disjoint_blocks, load_stage_records, sha256
from pom_audit.general_kernel import verify_minimax_certificate
from stage_gate import authorization


ROOT = Path(__file__).resolve().parent
UNIFORM = (1, 1, 1, 1, 1, 1, 1, 1)


def exact_text(value: F) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def exact_payload(value: Any) -> Any:
    if isinstance(value, F):
        return exact_text(value)
    if isinstance(value, dict):
        return {str(key): exact_payload(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [exact_payload(item) for item in value]
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    raise TypeError(f"tipo não serializável no certificado: {type(value)!r}")


def allocation_name(allocation: Sequence[int]) -> str:
    return "-".join(str(int(bits)) for bits in allocation)


def public_summary(evaluation: dict[str, Any]) -> dict[str, Any]:
    return {
        "allocation": list(evaluation["allocation"]),
        "mean_risk": exact_text(evaluation["mean_risk"]),
        "mean_risk_float": float(evaluation["mean_risk"]),
        "max_risk": exact_text(evaluation["max_risk"]),
        "max_risk_float": float(evaluation["max_risk"]),
        "zero_risk_blocks": evaluation["zero_risk_blocks"],
        "mean_states": exact_text(evaluation["mean_states"]),
        "mean_states_float": float(evaluation["mean_states"]),
        "exact_blocks": len(evaluation["block_results"]),
        "certificate_bundle_sha256": evaluation["certificate_bundle_sha256"],
    }


class CandidateEvaluator:
    def __init__(
        self,
        blocks: Sequence[Sequence[LongitudinalRecord]],
        protocol_sha256: str,
        *,
        workers: int = 1,
        root: Path = ROOT,
    ) -> None:
        if workers < 1 or workers > 8:
            raise ValueError("workers deve estar entre 1 e 8")
        self.blocks = blocks
        self.protocol_sha256 = protocol_sha256
        self.workers = workers
        self.root = root
        self.directory = root / "private" / "development_certificates"
        self.directory.mkdir(parents=True, exist_ok=True)
        self.cache: dict[tuple[int, ...], dict[str, Any]] = {}
        self.counter = 0

    def path(self, allocation: Sequence[int]) -> Path:
        return self.directory / f"allocation_{allocation_name(allocation)}.json"

    def _lightweight(
        self,
        allocation: tuple[int, ...],
        block_results: Sequence[dict[str, Any]],
        bundle_hash: str,
    ) -> dict[str, Any]:
        risks = [result["risk"] for result in block_results]
        return {
            "allocation": allocation,
            "mean_risk": sum(risks, F(0)) / len(risks),
            "max_risk": max(risks),
            "zero_risk_blocks": sum(risk == 0 for risk in risks),
            "mean_states": F(sum(result["states"] for result in block_results), len(block_results)),
            "block_results": [
                {
                    "risk": result["risk"],
                    "prior": list(result["prior"]),
                    "prior_support": list(result["prior_support"]),
                    "states": result["states"],
                }
                for result in block_results
            ],
            "certificate_bundle_sha256": bundle_hash,
        }

    def _read_existing(self, path: Path, allocation: tuple[int, ...]) -> dict[str, Any] | None:
        if not path.is_file():
            return None
        payload = json.loads(path.read_text(encoding="utf-8"))
        if (
            payload.get("protocol_sha256") != self.protocol_sha256
            or tuple(payload.get("allocation", [])) != allocation
            or len(payload.get("blocks", [])) != len(self.blocks)
        ):
            return None
        block_results: list[dict[str, Any]] = []
        for block in payload["blocks"]:
            kernel = [[F(value) for value in row] for row in block["kernel"]]
            targets = [F(value) for value in block["targets"]]
            scales = [F(value) for value in block["scales"]]
            decoder = [F(value) for value in block["certificate"]["primal"]["decoder"]]
            prior = [F(value) for value in block["certificate"]["dual"]["prior"]]
            verified = verify_minimax_certificate(kernel, targets, decoder, prior, scales)
            if not verified["optimal"]:
                raise ArithmeticError(f"certificado persistido não é exato: {path.name}")
            block_results.append(
                {
                    "risk": verified["lower"],
                    "prior": prior,
                    "prior_support": verified["prior_support"],
                    "states": len(kernel[0]),
                }
            )
        return self._lightweight(allocation, block_results, sha256(path))

    def __call__(self, allocation: tuple[int, ...]) -> dict[str, Any]:
        allocation = tuple(allocation)
        if allocation in self.cache:
            return self.cache[allocation]
        path = self.path(allocation)
        existing = self._read_existing(path, allocation)
        if existing is not None:
            self.cache[allocation] = existing
            print(f"[resume] {allocation_name(allocation)} risco={float(existing['mean_risk']):.6f}", flush=True)
            return existing
        if self.workers == 1:
            block_results = [evaluate_block(block, allocation) for block in self.blocks]
        else:
            with ThreadPoolExecutor(max_workers=self.workers) as executor:
                block_results = list(
                    executor.map(lambda block: evaluate_block(block, allocation), self.blocks)
                )
        bundle = {
            "stage": "development",
            "protocol_sha256": self.protocol_sha256,
            "allocation": list(allocation),
            "blocks": [
                {
                    "block_index": index,
                    "kernel": result["kernel"],
                    "alphabet": result["alphabet"],
                    "targets": result["targets"],
                    "scales": result["scales"],
                    "certificate": result["certificate"],
                }
                for index, result in enumerate(block_results)
            ],
        }
        temporary = path.with_suffix(".tmp")
        temporary.write_text(
            json.dumps(exact_payload(bundle), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )
        os.replace(temporary, path)
        evaluation = self._lightweight(allocation, block_results, sha256(path))
        self.cache[allocation] = evaluation
        self.counter += 1
        print(
            f"[{self.counter}] {allocation_name(allocation)} "
            f"risco={float(evaluation['mean_risk']):.6f} "
            f"estados={float(evaluation['mean_states']):.2f}",
            flush=True,
        )
        return evaluation


def distribution_summary(values: Sequence[F]) -> dict[str, Any]:
    ordered = sorted(values)
    if not ordered:
        raise ValueError("distribuição vazia")
    middle = F(ordered[(len(ordered) - 1) // 2] + ordered[len(ordered) // 2], 2)
    return {
        "minimum": exact_text(ordered[0]),
        "median": exact_text(middle),
        "maximum": exact_text(ordered[-1]),
        "mean": exact_text(sum(ordered, F(0)) / len(ordered)),
    }


def parser() -> argparse.ArgumentParser:
    command = argparse.ArgumentParser()
    command.add_argument("--workers", type=int, default=1)
    command.add_argument("--maximum-evaluations", type=int, default=50)
    command.add_argument("--beam-width", type=int, default=5)
    return command


def main() -> int:
    args = parser().parse_args()
    gate = authorization("development")
    if not gate["authorized"]:
        print(json.dumps(gate, indent=2, sort_keys=True, ensure_ascii=False))
        return 2
    config = json.loads((ROOT / "config" / "metadata_protocol.json").read_text(encoding="utf-8"))
    rule = config["primary_comparison"]["candidate_rule"]
    if args.maximum_evaluations != rule["maximum_exact_candidate_evaluations"]:
        raise ValueError("orçamento de avaliações diverge do protocolo")
    if args.beam_width != rule["beam_width"]:
        raise ValueError("largura do feixe diverge do protocolo")
    records, data_audit = load_stage_records("development")
    blocks, remainder = disjoint_blocks(
        records,
        config["split"]["block_order_salt"],
        config["primary_comparison"]["confirmation_block_size"],
    )
    if not blocks:
        raise ValueError("nenhum bloco completo de desenvolvimento")
    evaluator = CandidateEvaluator(
        blocks,
        gate["protocol_sha256"],
        workers=args.workers,
    )
    guided = guided_search(
        blocks,
        evaluator,
        maximum_evaluations=args.maximum_evaluations,
        beam_width=args.beam_width,
    )
    random_allocations = random_catalog(
        rule["random_search_seed"],
        args.maximum_evaluations,
    )
    random_results = sorted(
        (evaluator(allocation) for allocation in random_allocations),
        key=lambda item: (item["mean_risk"], item["allocation"]),
    )
    coverage_allocation = coverage_weighted_allocation(records)
    coverage_result = evaluator(coverage_allocation)
    uniform_result = evaluator(UNIFORM)

    methods: dict[tuple[int, ...], set[str]] = {}
    for result in guided:
        methods.setdefault(tuple(result["allocation"]), set()).add("certificate_guided")
    for result in random_results:
        methods.setdefault(tuple(result["allocation"]), set()).add("random_seeded")
    methods.setdefault(coverage_allocation, set()).add("coverage_weighted_target_blind")
    methods.setdefault(UNIFORM, set()).add("uniform")
    catalog_entries = []
    for allocation in sorted(methods):
        evaluation = evaluator(allocation)
        catalog_entries.append(
            {
                **public_summary(evaluation),
                "methods": sorted(methods[allocation]),
            }
        )
    results_dir = ROOT / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    catalog_path = results_dir / "development_candidate_catalog.json"
    catalog_payload = {
        "stage": "development",
        "protocol_sha256": gate["protocol_sha256"],
        "all_blocks_exactly_certified": True,
        "guided_evaluations": len(guided),
        "random_evaluations": len(random_results),
        "unique_allocations": len(catalog_entries),
        "entries": catalog_entries,
    }
    catalog_path.write_text(
        json.dumps(catalog_payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    development_path = results_dir / "development_result.json"
    development = {
        "status": "development_complete_exact",
        "protocol_sha256": gate["protocol_sha256"],
        "identifiers_emitted": False,
        "data_audit": data_audit,
        "complete_blocks": len(blocks),
        "block_size": len(blocks[0]),
        "unused_eligible_records": len(remainder),
        "target_summary": distribution_summary([record.target for record in records]),
        "coverage_summary": distribution_summary([record.coverage for record in records]),
        "guided_best": public_summary(guided[0]),
        "random_best": public_summary(random_results[0]),
        "uniform": public_summary(uniform_result),
        "coverage_weighted": public_summary(coverage_result),
        "coverage_weighted_allocation": list(coverage_allocation),
        "candidate_catalog_sha256": sha256(catalog_path),
        "exhaustive_catalog_size": 1107,
        "exhaustive_search_executed": False,
        "exhaustive_search_reason": "catalog_size_exceeds_prespecified_threshold_250",
    }
    development_path.write_text(
        json.dumps(development, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(development, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
