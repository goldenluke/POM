#!/usr/bin/env python3
"""Gera o certificado reproduzível do catálogo racional de intervenção."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from pom_audit.intervention_cli import intervention_payload


PROJECT = Path(__file__).resolve().parent
WORKSPACE = PROJECT.parent


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def main() -> int:
    example = PROJECT / "examples" / "intervention_catalog.json"
    problem = json.loads(example.read_text(encoding="utf-8"))
    payload = intervention_payload(problem)
    output = PROJECT / "results" / "intervention_catalog_demo"
    output.mkdir(parents=True, exist_ok=True)
    certificate = output / "certificate.json"
    certificate.write_text(
        json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    code_files = [
        Path(__file__),
        PROJECT / "src" / "pom_audit" / "finite_solver.py",
        PROJECT / "src" / "pom_audit" / "general_kernel.py",
        PROJECT / "src" / "pom_audit" / "intervention.py",
        PROJECT / "src" / "pom_audit" / "intervention_cli.py",
        PROJECT / "src" / "pom_audit" / "minimax.py",
        PROJECT / "tests" / "test_intervention.py",
        example,
        PROJECT / "pyproject.toml",
        WORKSPACE / "Otimizacao_de_Representacoes_Orientada_por_Certificados_de_Recuperabilidade.md",
    ]
    manifest = {
        "certificate_sha256": sha256(certificate),
        "code_and_article_sha256": {
            str(path.relative_to(WORKSPACE)): sha256(path) for path in code_files
        },
        "verification": (
            "exact rational primal-dual bounds, exhaustive finite catalog, "
            "and exact garbling composition"
        ),
    }
    manifest_path = output / "manifest.json"
    manifest_path.write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"CERTIFICATE={certificate}")
    print(f"MANIFEST={manifest_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
