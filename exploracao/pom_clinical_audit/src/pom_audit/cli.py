"""Interface de linha de comando para certificados de kernels finitos."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from .general_kernel import (
    critical_witness_by_enumeration,
    normalize_problem,
    rational_summary,
    support_witness_from_certificate,
    verify_solver_result,
)
from .minimax import solve_kernel


def certificate_payload(problem: dict[str, Any], *, include_profile: bool = False) -> dict[str, Any]:
    """Resolve uma entrada JSON e recompõe o certificado sem confiar no PL."""

    if not isinstance(problem, dict) or "kernel" not in problem or "targets" not in problem:
        raise ValueError("entrada deve conter kernel e targets")
    kernel, targets, scales = normalize_problem(
        problem["kernel"],
        problem["targets"],
        problem.get("scales"),
    )
    result = solve_kernel(kernel, targets, scales)
    certificate = verify_solver_result(kernel, targets, result, scales)
    output: dict[str, Any] = {
        "problem": {
            "histories": len(targets),
            "outputs": len(kernel[0]),
            "kernel": [[str(value) for value in row] for row in kernel],
            "targets": [str(value) for value in targets],
            "scales": [str(value) for value in scales],
        },
        "certificate": {
            **rational_summary(certificate),
            "method": result.get("method"),
            "decoder": [str(value) for value in result["decoder"]],
            "prior": [str(value) for value in result["prior"]],
            "signed": [
                [str(value) for value in row]
                for row in certificate["dual"]["signed"]
            ],
            "median_intervals": [
                [str(lower), str(upper)]
                for lower, upper in certificate["dual"]["median_intervals"]
            ],
        },
        "status": "exact" if certificate["optimal"] else "bounded",
    }
    if certificate["optimal"]:
        witness = support_witness_from_certificate(
            kernel,
            targets,
            result["decoder"],
            result["prior"],
            scales,
        )
        output["support_witness"] = {
            "indices": witness["indices"],
            "risk": str(witness["risk"]),
            "cardinality_minimal": False,
            "interpretation": "testemunha exata; minimalidade por cardinalidade requer busca adicional",
        }
    if include_profile:
        if not certificate["optimal"]:
            raise ArithmeticError("perfil exige risco global certificado exatamente")
        critical = critical_witness_by_enumeration(kernel, targets, scales)
        output["critical_witness"] = {
            "order": critical["critical_order"],
            "indices": list(critical["witness"]),
            "risk": str(critical["risk"]),
            "helly_bound": critical["helly_bound"],
            "solver_calls": critical["solver_calls"],
        }
        if (
            "support_witness" in output
            and len(output["support_witness"]["indices"]) == critical["critical_order"]
        ):
            output["support_witness"]["cardinality_minimal"] = True
            output["support_witness"]["interpretation"] = (
                "testemunha exata com cardinalidade mínima certificada pelo perfil"
            )
    return output


def parser() -> argparse.ArgumentParser:
    command = argparse.ArgumentParser(
        prog="pom-audit",
        description="Certifica risco minimax em um kernel estocástico finito.",
    )
    command.add_argument("problem", type=Path, help="JSON com kernel, targets e scales opcionais")
    command.add_argument("--profile", action="store_true", help="enumera suportes pequenos e certifica a ordem crítica")
    command.add_argument("--output", type=Path, help="arquivo JSON de saída; stdout quando omitido")
    return command


def main(argv: list[str] | None = None) -> int:
    args = parser().parse_args(argv)
    try:
        problem = json.loads(args.problem.read_text(encoding="utf-8"))
        payload = certificate_payload(problem, include_profile=args.profile)
        encoded = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
        if args.output is None:
            sys.stdout.write(encoded)
        else:
            args.output.write_text(encoded, encoding="utf-8")
    except (OSError, ValueError, TypeError, ArithmeticError, json.JSONDecodeError) as error:
        sys.stderr.write(f"erro: {error}\n")
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
