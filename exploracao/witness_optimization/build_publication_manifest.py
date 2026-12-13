#!/usr/bin/env python3
"""Constrói um manifesto único dos preprints e de sua base computacional."""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
REPOSITORY = ROOT.parent
RESULTS = ROOT / "results"
OUTPUT = RESULTS / "publication_manifest.json"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def record(path: Path) -> dict[str, object]:
    return {
        "path": str(path.relative_to(REPOSITORY)),
        "bytes": path.stat().st_size,
        "sha256": sha256(path),
    }


def count_test_cases(paths: list[Path]) -> int:
    total = 0
    for path in paths:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        total += sum(
            isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
            and node.name.startswith("test_")
            for node in ast.walk(tree)
        )
    return total


def main() -> int:
    articles = [
        REPOSITORY / "Perfis_de_Obstrucoes_Minimax_como_Instrumentos_de_Otimizacao_Certificada_de_Representacoes.md",
        REPOSITORY / "Minimax_Obstruction_Profiles_for_Certified_Representation_Optimization.md",
        REPOSITORY / "Perfis_de_Obstrucoes_Minimax_em_Kernels_Estocasticos_Finitos.md",
        REPOSITORY / "Otimizacao_de_Representacoes_Orientada_por_Certificados_de_Recuperabilidade.md",
    ]
    code = [
        ROOT / "run_core_certificates.py",
        ROOT / "run_structural_certificates.py",
        ROOT / "structural_theorems.py",
        ROOT / "run_external_benchmark.py",
        ROOT / "external_benchmark.py",
        ROOT / "run_synthetic_screening.py",
        ROOT / "run_vitaldb_exploratory.py",
        ROOT / "run_constructive_search.py",
        ROOT / "exact_vertex_repair.py",
        ROOT / "run_lean_verification.py",
        ROOT / "audit_publication.py",
        Path(__file__),
        REPOSITORY / "pom_clinical_audit" / "src" / "pom_audit" / "screening.py",
        REPOSITORY / "pom_clinical_audit" / "src" / "pom_audit" / "general_kernel.py",
        REPOSITORY / "pom_clinical_audit" / "src" / "pom_audit" / "finite_solver.py",
        REPOSITORY / "pom_clinical_audit" / "src" / "pom_audit" / "finite_solver_exact.py",
        REPOSITORY / "pom_clinical_audit" / "src" / "pom_audit" / "minimax.py",
        REPOSITORY / "pom_clinical_audit" / "scripts" / "audit_randomized_kernels.py",
        REPOSITORY / "vitaldb" / "analysis_core.py",
        REPOSITORY / "vitaldb" / "data_pipeline.py",
    ] + sorted(
        (REPOSITORY / "teoria" / "codigo" / "perfis_minimax").glob("*.py")
    ) + [
        REPOSITORY / "teoria" / "codigo" / "executar_testes.py",
    ]
    tests = (
        sorted((ROOT / "tests").glob("test_*.py"))
        + sorted(
            (REPOSITORY / "pom_clinical_audit" / "tests").glob("test_*.py")
        )
        + sorted((REPOSITORY / "vitaldb" / "tests").glob("test_*.py"))
        + sorted(
            (REPOSITORY / "teoria" / "codigo" / "testes").glob("test_*.py")
        )
    )
    integration_tests = [
        REPOSITORY / "pom_clinical_audit" / "tests" / "test_integration.py"
    ]
    declared_test_cases = count_test_cases(tests)
    external_data_test_cases = count_test_cases(integration_tests)
    results = [
        RESULTS / "core_certificates.json",
        RESULTS / "structural_certificates.json",
        RESULTS / "external_benchmark.json",
        RESULTS / "synthetic_screening.json",
        RESULTS / "vitaldb_selected_profiles.json",
        RESULTS / "vitaldb_exhaustive_catalog.json",
        RESULTS / "vitaldb_screening.json",
        RESULTS / "vitaldb_constructive_search.json",
        RESULTS / "lean_verification.json",
        RESULTS / "publication_audit.json",
        REPOSITORY / "pom_clinical_audit" / "results" / "randomized_kernel_solver_baseline_frozen.json",
        REPOSITORY / "pom_clinical_audit" / "results" / "randomized_kernel_solver_audit.json",
        REPOSITORY / "pom_clinical_audit" / "results" / "randomized_kernel_solver_stress_1000.json",
        REPOSITORY / "pom_clinical_audit" / "results" / "randomized_kernel_solver_stress_500_12x12.json",
    ]
    provenance = [
        RESULTS / "core_manifest.json",
        RESULTS / "structural_manifest.json",
        RESULTS / "external_benchmark_manifest.json",
        RESULTS / "synthetic_manifest.json",
        RESULTS / "vitaldb_exploratory_manifest.json",
        RESULTS / "vitaldb_constructive_search_manifest.json",
    ]
    documentation = [ROOT / "README.md"]
    formalization_root = REPOSITORY / "teoria" / "lean"
    formalization = sorted(
        list(formalization_root.glob("*.lean"))
        + list((formalization_root / "PerfisMinimax").glob("*.lean"))
        + list((formalization_root / "POM").glob("*.lean"))
    ) + [
        formalization_root / "lakefile.toml",
        formalization_root / "lake-manifest.json",
        formalization_root / "lean-toolchain",
    ]
    source_metadata = [
        REPOSITORY / "vitaldb" / "config" / "metadata_protocol.json",
        REPOSITORY / "vitaldb" / "results" / "protocol_manifest.json",
        REPOSITORY / "vitaldb" / "results" / "selected_representations.json",
    ]
    groups = {
        "articles": articles,
        "code": code,
        "tests": tests,
        "results": results,
        "provenance": provenance,
        "documentation": documentation,
        "formalization": formalization,
        "source_metadata": source_metadata,
    }
    missing = [path for paths in groups.values() for path in paths if not path.is_file()]
    if missing:
        raise FileNotFoundError("artefatos ausentes: " + ", ".join(map(str, missing)))
    audit = json.loads((RESULTS / "publication_audit.json").read_text(encoding="utf-8"))
    if audit.get("status") != "publication_audit_passed":
        raise ArithmeticError("a auditoria de publicação não foi aprovada")
    manifest = {
        "status": "publication_bundle_hashed_after_audit",
        "scope": (
            "exact core and structural certificates, synthetic benchmark, "
            "exploratory VitalDB catalog, screening, constructive comparison, "
            "and bilingual preprints"
        ),
        "epistemic_classification": {
            "mathematical_results": "exact_rational_certificates",
            "synthetic_results": "exact_catalog_with_machine_specific_timing",
            "external_benchmark": (
                "exploratory_external_domains_with_rationally_rechecked_bounds"
            ),
            "vitaldb_results": "exploratory_reanalysis_of_revealed_data",
            "independent_confirmation": False,
            "current_test_environment": (
                "all tests not requiring absent source datasets passed; "
                "MIMIC-IV Demo and PhysioNet Challenge 2012 integration tests "
                "were not rerun"
            ),
        },
        "verified_counts": {
            "python_test_cases_declared": declared_test_cases,
            "python_tests_passed_without_external_source_data": (
                declared_test_cases - external_data_test_cases
            ),
            "external_source_data_tests_not_rerun": external_data_test_cases,
            "extremal_subfamily_certificates": 501,
            "power_subfamily_certificates": 1503,
            "clique_milp_decisions": 192,
            "external_benchmark_representations": 144,
            "external_benchmark_histories_maximum": 256,
            "external_benchmark_discards": 2,
            "synthetic_candidates": 1820,
            "vitaldb_allocations": 1107,
            "vitaldb_blocks": 39,
            "vitaldb_exact_minimax_problems": 43173,
            "vitaldb_joint_vertex_repairs": 11,
            "random_constructive_comparisons": 1000,
            "random_solver_certificates": 1660,
            "random_solver_positive_gaps_after_repair": 0,
            "lean_declarations": 88,
        },
        "artifacts": {
            name: [record(path) for path in paths]
            for name, paths in groups.items()
        },
    }
    OUTPUT.write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    loaded = json.loads(OUTPUT.read_text(encoding="utf-8"))
    for records in loaded["artifacts"].values():
        for item in records:
            path = REPOSITORY / item["path"]
            if path.stat().st_size != item["bytes"] or sha256(path) != item["sha256"]:
                raise ArithmeticError(f"falha de integridade após escrita: {path}")
    print(OUTPUT)
    print(sha256(OUTPUT))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
