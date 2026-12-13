"""Avaliação exata e retomável para estágios posteriores ao desenvolvimento."""

from __future__ import annotations

import json
import os
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from typing import Any, Sequence

from analysis_core import LongitudinalRecord, evaluate_block
from data_pipeline import sha256
from pom_audit.general_kernel import verify_minimax_certificate
from run_development import allocation_name, exact_payload, exact_text, public_summary


ROOT = Path(__file__).resolve().parent


class StageEvaluator:
    def __init__(
        self,
        stage: str,
        blocks: Sequence[Sequence[LongitudinalRecord]],
        protocol_sha256: str,
        *,
        workers: int = 1,
        root: Path = ROOT,
    ) -> None:
        if stage not in {"validation", "confirmation"}:
            raise ValueError("estágio de avaliação inválido")
        if workers < 1 or workers > 8:
            raise ValueError("workers deve estar entre 1 e 8")
        self.stage = stage
        self.blocks = blocks
        self.protocol_sha256 = protocol_sha256
        self.workers = workers
        self.root = root
        self.directory = root / "private" / f"{stage}_certificates"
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
            payload.get("stage") != self.stage
            or payload.get("protocol_sha256") != self.protocol_sha256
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
            certificate = verify_minimax_certificate(kernel, targets, decoder, prior, scales)
            if not certificate["optimal"]:
                raise ArithmeticError(f"certificado persistido inválido: {path.name}")
            block_results.append(
                {
                    "risk": certificate["lower"],
                    "prior": prior,
                    "prior_support": certificate["prior_support"],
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
            print(
                f"[resume:{self.stage}] {allocation_name(allocation)} "
                f"risco={float(existing['mean_risk']):.6f}",
                flush=True,
            )
            return existing
        if self.workers == 1:
            block_results = [evaluate_block(block, allocation) for block in self.blocks]
        else:
            with ThreadPoolExecutor(max_workers=self.workers) as executor:
                block_results = list(
                    executor.map(lambda block: evaluate_block(block, allocation), self.blocks)
                )
        bundle = {
            "stage": self.stage,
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
            f"[{self.counter}:{self.stage}] {allocation_name(allocation)} "
            f"risco={float(evaluation['mean_risk']):.6f}",
            flush=True,
        )
        return evaluation


def selection_key(evaluation: dict[str, Any]) -> tuple[F, tuple[int, ...]]:
    return evaluation["mean_risk"], tuple(evaluation["allocation"])


def select_method(
    catalog_entries: Sequence[dict[str, Any]],
    evaluations: dict[tuple[int, ...], dict[str, Any]],
    method: str,
) -> dict[str, Any]:
    eligible = [
        evaluations[tuple(entry["allocation"])]
        for entry in catalog_entries
        if method in entry["methods"]
    ]
    if not eligible:
        raise ValueError(f"método sem candidatas: {method}")
    return min(eligible, key=selection_key)


def summary_with_method(evaluation: dict[str, Any], method: str) -> dict[str, Any]:
    return {"method": method, **public_summary(evaluation)}
