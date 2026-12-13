"""CLI para seleção exata em catálogos finitos de representações."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from .intervention import (
    certify_finite_catalog,
    garbling_monotonicity_certificate,
    serializable_catalog,
)


def intervention_payload(problem: dict[str, Any]) -> dict[str, Any]:
    if not isinstance(problem, dict):
        raise ValueError("entrada deve ser um objeto JSON")
    required = ("targets", "budget", "candidates")
    if any(key not in problem for key in required):
        raise ValueError("entrada deve conter targets, budget e candidates")
    result = certify_finite_catalog(
        problem["candidates"],
        problem["targets"],
        problem["budget"],
        problem.get("scales"),
        reference_prior=problem.get("reference_prior"),
    )
    payload: dict[str, Any] = {
        "catalog": serializable_catalog(result),
        "status": "exact",
    }
    dominance = problem.get("garbling_certificate")
    if dominance is not None:
        by_name = {
            str(candidate["identifier"]): candidate
            for candidate in problem["candidates"]
        }
        informative_id = str(dominance["informative"])
        coarsened_id = str(dominance["coarsened"])
        if informative_id not in by_name or coarsened_id not in by_name:
            raise ValueError("certificado de garbling referencia candidato ausente")
        certificate = garbling_monotonicity_certificate(
            by_name[informative_id]["kernel"],
            by_name[coarsened_id]["kernel"],
            dominance["garbling"],
            problem["targets"],
            problem.get("scales"),
        )
        payload["garbling_certificate"] = {
            "informative": informative_id,
            "coarsened": coarsened_id,
            "composition_exact": certificate["composition_exact"],
            "informative_risk": str(certificate["informative_risk"]),
            "coarsened_risk": str(certificate["coarsened_risk"]),
            "improvement": str(certificate["improvement"]),
            "lifted_decoder": [str(value) for value in certificate["lifted_decoder"]],
            "lifted_upper": str(certificate["lifted_upper"]),
            "jensen_by_history": certificate["jensen_by_history"],
        }
    return payload


def parser() -> argparse.ArgumentParser:
    command = argparse.ArgumentParser(
        prog="pom-audit-select",
        description="Seleciona e certifica uma representação em catálogo finito.",
    )
    command.add_argument("problem", type=Path)
    command.add_argument("--output", type=Path)
    return command


def main(argv: list[str] | None = None) -> int:
    args = parser().parse_args(argv)
    try:
        problem = json.loads(args.problem.read_text(encoding="utf-8"))
        encoded = json.dumps(
            intervention_payload(problem),
            indent=2,
            sort_keys=True,
            ensure_ascii=False,
        ) + "\n"
        if args.output is None:
            sys.stdout.write(encoded)
        else:
            args.output.write_text(encoded, encoding="utf-8")
    except (OSError, ValueError, TypeError, ArithmeticError, KeyError, json.JSONDecodeError) as error:
        sys.stderr.write(f"erro: {error}\n")
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
