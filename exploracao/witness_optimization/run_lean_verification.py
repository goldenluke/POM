#!/usr/bin/env python3
"""Recompila o núcleo Lean e registra uma auditoria verificável das fontes."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
REPOSITORY = ROOT.parent
FORMALIZATION = REPOSITORY / "teoria" / "lean"
LEAN_ENVIRONMENT = REPOSITORY / "formalizacao"
OUTPUT = ROOT / "results" / "lean_verification.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COMPILED_SUFFIXES = (".olean", ".ilean", ".olean.hash")
PROJECT_NAMESPACES = ("PerfisMinimax", "POM")
DEPENDENCY_BLOCK = re.compile(
    r"'(?P<name>[^']+)' depends on axioms: \[(?P<axioms>[^\]]*)\]"
)
NO_DEPENDENCY_BLOCK = re.compile(
    r"'(?P<name>[^']+)' does not depend on any axioms"
)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_record(path: Path) -> dict[str, object]:
    return {
        "path": str(path.relative_to(REPOSITORY)),
        "bytes": path.stat().st_size,
        "sha256": sha256(path),
    }


def parse_dependencies(stdout: str) -> list[dict[str, object]]:
    positioned: list[tuple[int, dict[str, object]]] = []
    for match in DEPENDENCY_BLOCK.finditer(stdout):
        raw_axioms = match.group("axioms").strip()
        axioms = (
            [] if not raw_axioms
            else [item.strip() for item in raw_axioms.split(",")]
        )
        positioned.append((
            match.start(),
            {"name": match.group("name"), "axioms": axioms},
        ))
    for match in NO_DEPENDENCY_BLOCK.finditer(stdout):
        positioned.append((
            match.start(),
            {"name": match.group("name"), "axioms": []},
        ))
    return [entry for _, entry in sorted(positioned, key=lambda item: item[0])]


def project_artifacts_in(paths: list[Path]) -> list[Path]:
    """Localiza artefatos que poderiam satisfazer imports deste projeto."""
    artifacts: set[Path] = set()
    for root in paths:
        for namespace in PROJECT_NAMESPACES:
            for suffix in COMPILED_SUFFIXES:
                direct = root / f"{namespace}{suffix}"
                if direct.is_file():
                    artifacts.add(direct.resolve())
            namespace_root = root / namespace
            if namespace_root.is_dir():
                for suffix in COMPILED_SUFFIXES:
                    artifacts.update(
                        path.resolve()
                        for path in namespace_root.rglob(f"*{suffix}")
                    )
    return sorted(artifacts)


def main() -> int:
    environment = os.environ.copy()
    lean_executable = subprocess.run(
        ["lake", "env", "which", "lean"],
        cwd=LEAN_ENVIRONMENT,
        env=environment,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    lake_lean_path = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=LEAN_ENVIRONMENT,
        env=environment,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    modules = (
        "POM/KernelFinito.lean",
        "POM/KernelAnalitico.lean",
        "POM/MinimaxFinito.lean",
        "PerfisMinimax/Basico.lean",
        "PerfisMinimax/Estrelas.lean",
        "PerfisMinimax/Estabilidade.lean",
        "PerfisMinimax/Perfil.lean",
        "PerfisMinimax/FormaNormal.lean",
        "PerfisMinimax/Extensoes.lean",
        "PerfisMinimax/ResultadosAdicionais.lean",
        "PerfisMinimax/EstruturaEsparsa.lean",
        "PerfisMinimax/LeisBinomiais.lean",
        "PerfisMinimax/NecessidadeGeometrica.lean",
        "PerfisMinimax/GrafosPonderados.lean",
        "PerfisMinimax/Realizabilidade.lean",
        "PerfisMinimax/RepresentacaoGrafica.lean",
        "PerfisMinimax/KernelGrafico.lean",
        "PerfisMinimax/PerfilGrafico.lean",
        "PerfisMinimax/HypergrafosPonderados.lean",
        "PerfisMinimax/InterpolacaoVetorial.lean",
        "PerfisMinimax/CoeficientesLagrange.lean",
        "PerfisMinimax/ConstrucaoVetorial.lean",
        "PerfisMinimax/KernelVetorial.lean",
        "PerfisMinimax/ColunasVetoriais.lean",
        "PerfisMinimax/BayesVetorial.lean",
        "PerfisMinimax/MinimaxVetorial.lean",
        "PerfisMinimax/PerfilVetorialCompleto.lean",
        "PerfisMinimax/RealizabilidadeVetorial.lean",
        "PerfisMinimax/ContraexemploMetrico.lean",
        "PerfisMinimax/FusaoUniversal.lean",
        "PerfisMinimax/Garbling.lean",
        "PerfisMinimax/OtimizacaoAdaptativa.lean",
        "PerfisMinimax/ComplexidadeFormal.lean",
        "PerfisMinimax/ComplexidadeCertificada.lean",
        "PerfisMinimax/AlgoritmosCertificados.lean",
        "PerfisMinimax/SolverCertificado.lean",
        "PerfisMinimax/EscalonadorCertificado.lean",
        "PerfisMinimax/CertificateReplay.lean",
        "PerfisMinimax/EstimacaoEmpirica.lean",
        "PerfisMinimax/EmpiricalReplay.lean",
        "PerfisMinimax.lean",
    )
    project_builds = {
        (LEAN_ENVIRONMENT / ".lake" / "build" / "lib" / "lean").resolve(),
        (REPOSITORY / ".lake" / "build" / "lib" / "lean").resolve(),
    }
    dependency_paths: list[Path] = []
    for entry in lake_lean_path.split(os.pathsep):
        path = Path(entry)
        resolved = (
            path.resolve()
            if path.is_absolute()
            else (LEAN_ENVIRONMENT / path).resolve()
        )
        if resolved not in project_builds:
            dependency_paths.append(resolved)

    foreign_project_artifacts = project_artifacts_in(dependency_paths)
    if foreign_project_artifacts:
        rendered = "\n".join(str(path) for path in foreign_project_artifacts)
        raise AssertionError(
            "artefatos compilados dos namespaces do projeto foram encontrados "
            f"nos caminhos de dependência:\n{rendered}"
        )
    ignored_persistent_artifacts = project_artifacts_in(
        [FORMALIZATION, *sorted(project_builds)]
    )

    source_files = sorted(FORMALIZATION.rglob("*.lean"))
    source_relatives = {
        str(source.relative_to(FORMALIZATION)) for source in source_files
    }
    expected_sources = {*modules, "Verificacao.lean"}
    if source_relatives != expected_sources:
        missing = sorted(expected_sources - source_relatives)
        uncompiled = sorted(source_relatives - expected_sources)
        raise AssertionError(
            "a lista de compilação não coincide com as fontes Lean; "
            f"ausentes={missing}, não compiladas={uncompiled}"
        )

    outputs: list[str] = []
    compiled_records: list[dict[str, object]] = []
    with tempfile.TemporaryDirectory(prefix="perfis_minimax_lean_") as directory:
        snapshot = Path(directory) / "sources"
        build = Path(directory) / "build" / "lib" / "lean"
        build.mkdir(parents=True)
        # Copia somente fontes Lean: nenhum artefato compilado do projeto entra
        # no snapshot. O LEAN_PATH exclui deliberadamente `.lake/build` deste
        # projeto; mantém apenas o build temporário e dependências externas.
        for source in source_files:
            destination = snapshot / source.relative_to(FORMALIZATION)
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, destination)
            if sha256(source) != sha256(destination):
                raise AssertionError(
                    f"a cópia temporária diverge da fonte: {source}"
                )
        snapshot_artifacts = [
            path
            for suffix in COMPILED_SUFFIXES
            for path in snapshot.rglob(f"*{suffix}")
        ]
        if snapshot_artifacts:
            raise AssertionError(
                "o snapshot de fontes contém artefatos compilados: "
                + ", ".join(str(path) for path in snapshot_artifacts)
            )
        environment["LEAN_PATH"] = os.pathsep.join(
            [str(build), *(str(path) for path in dependency_paths)]
        )
        active_lean_paths = {
            Path(entry).resolve()
            for entry in environment["LEAN_PATH"].split(os.pathsep)
        }
        if project_builds & active_lean_paths:
            raise AssertionError("o build persistente do projeto entrou no LEAN_PATH")
        for relative in modules:
            source = snapshot / relative
            output = build / Path(relative).with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            if output.exists():
                raise AssertionError(f"saída temporária preexistente: {output}")
            completed = subprocess.run(
                [
                    lean_executable, "-R", str(snapshot),
                    "-o", str(output), str(source),
                ],
                cwd=snapshot,
                env=environment,
                check=False,
                capture_output=True,
                text=True,
            )
            outputs.append(completed.stdout + completed.stderr)
            if completed.returncode != 0:
                print("".join(outputs), end="")
                raise SystemExit(completed.returncode)
            if not output.is_file():
                raise AssertionError(f"Lean não produziu a saída esperada: {output}")
            compiled_records.append({
                "module": relative,
                "source_sha256": sha256(source),
                "olean_sha256": sha256(output),
            })
        verification_output = build / "Verificacao.olean"
        if verification_output.exists():
            raise AssertionError(
                f"saída temporária preexistente: {verification_output}"
            )
        completed = subprocess.run(
            [
                lean_executable, "-R", str(snapshot),
                "-o", str(verification_output),
                str(snapshot / "Verificacao.lean"),
            ],
            cwd=snapshot,
            env=environment,
            check=False,
            capture_output=True,
            text=True,
        )
        outputs.append(completed.stdout + completed.stderr)
        if completed.returncode != 0:
            print("".join(outputs), end="")
            raise SystemExit(completed.returncode)
        if not verification_output.is_file():
            raise AssertionError(
                f"Lean não produziu a saída esperada: {verification_output}"
            )
        compiled_records.append({
            "module": "Verificacao.lean",
            "source_sha256": sha256(snapshot / "Verificacao.lean"),
            "olean_sha256": sha256(verification_output),
        })
    combined = "".join(outputs)

    declarations = parse_dependencies(combined)
    names = [entry["name"] for entry in declarations]
    if len(declarations) != 402 or len(set(names)) != 402:
        raise AssertionError(
            f"esperadas 402 declarações Lean distintas; encontradas {len(declarations)}"
        )
    used_axioms = {
        axiom
        for declaration in declarations
        for axiom in declaration["axioms"]
    }
    unexpected = used_axioms - ALLOWED_AXIOMS
    if unexpected:
        raise AssertionError(f"axiomas inesperados: {sorted(unexpected)}")
    if "sorryAx" in combined:
        raise AssertionError("a saída Lean contém sorryAx")

    lean_version = subprocess.run(
        [lean_executable, "--version"],
        cwd=LEAN_ENVIRONMENT,
        env=environment,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    source_paths = sorted(
        list(FORMALIZATION.glob("*.lean"))
        + list((FORMALIZATION / "PerfisMinimax").glob("*.lean"))
        + list((FORMALIZATION / "POM").glob("*.lean"))
    ) + [
        FORMALIZATION / "lakefile.toml",
        FORMALIZATION / "lake-manifest.json",
        FORMALIZATION / "lean-toolchain",
    ]
    report = {
        "status": "lean_verification_passed",
        "scope": (
            "finite minimax, finite stochastic kernels, weighted medians, "
            "Helly, profiles, stability, heterogeneous stars, sparse balanced "
            "decompositions, binomial order laws, weighted graph restrictions, "
            "metric counterexamples, inverse realizability by extremal blocks, "
            "the exact weighted graph-density dual identity, and the complete "
            "paired graph-to-stochastic-kernel minimax bridge including its "
            "cardinality-truncated sparse-prior profile, and the exact "
            "weighted hypergraph-density dual functional identity including "
            "its cardinality-truncated sparse-prior profile, and the local "
            "weighted affine L1 interpolation minimum with the corresponding "
            "moment-to-residual identity, including the explicit Lagrange "
            "nodal coefficients and their exact moment laws; "
            "the polynomial residual hyperplane and its exact local optimum; "
            "the explicitly normalized vector-hypergraph stochastic kernel; "
            "the exact shared and private column minima of that kernel; "
            "the exact fixed-prior vector Bayes minimum as the hypergraph "
            "functional; the compact simplex normal form for vector columns, "
            "its exact minimax value as weighted hypergraph density, the "
            "constructive Lagrange transport back to admissible polynomial "
            "actions, the exact minimax value of every nonempty subfamily, "
            "and the resulting cardinal profile as truncated weighted "
            "hypergraph density, including the closed binomial profile of "
            "the complete uniform hypergraph; "
            "the vector expanded-profile local/global equivalence, the "
            "canonical inverse envelope by extremal blocks, the equivalent "
            "linear dimension inequalities, and the exact least admissible "
            "expanded dimension; the rational primal--dual certificate "
            "checker and a concrete certificate replay; the executable "
            "certified scheduler; exact empirical count normalization, "
            "pushforward-kernel stochasticity, timing arithmetic, and frozen "
            "arithmetic replays. It excludes the external optimizer, data "
            "extraction and the physical clock observations themselves"
        ),
        "command": "python3 witness_optimization/run_lean_verification.py",
        "lean_version": lean_version,
        "toolchain": (FORMALIZATION / "lean-toolchain").read_text(
            encoding="utf-8"
        ).strip(),
        "declaration_count": len(declarations),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "used_axioms": sorted(used_axioms),
        "sorry_ax_present": False,
        "source_snapshot": "temporary_source_only_copy",
        "source_snapshot_hashes_match": True,
        "source_manifest_complete": True,
        "project_build_in_lean_path": False,
        "foreign_project_artifacts_in_dependency_paths": [],
        "persistent_project_artifacts_ignored": [
            str(path) for path in ignored_persistent_artifacts
        ],
        "temporary_project_olean_only": True,
        "temporary_compiled_artifact_count": len(compiled_records),
        "temporary_compiled_artifacts": compiled_records,
        "generated_certificate_replay": source_record(
            REPOSITORY / "teoria" / "lean" / "PerfisMinimax" /
            "CertificateReplay.lean"
        ),
        "generated_empirical_replay": source_record(
            REPOSITORY / "teoria" / "lean" / "PerfisMinimax" /
            "EmpiricalReplay.lean"
        ),
        "declarations": declarations,
        "sources": [source_record(path) for path in source_paths],
        "compiler_output_sha256": hashlib.sha256(combined.encode()).hexdigest(),
    }
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(
        json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(OUTPUT)
    print(json.dumps({
        "status": report["status"],
        "lean_version": lean_version,
        "declaration_count": len(declarations),
        "used_axioms": sorted(used_axioms),
    }, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
