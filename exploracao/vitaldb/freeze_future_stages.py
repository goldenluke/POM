#!/usr/bin/env python3
"""Congela código de validação, confirmação e IA antes de baixar validação."""

from __future__ import annotations

import json
import platform
from pathlib import Path

from data_pipeline import sha256
from stage_gate import authorization


ROOT = Path(__file__).resolve().parent
WORKSPACE = ROOT.parent


def main() -> int:
    development_gate = authorization("development")
    if not development_gate["authorized"]:
        print(json.dumps(development_gate, indent=2, sort_keys=True, ensure_ascii=False))
        return 2
    development_lock = ROOT / "config" / "frozen_after_development.json"
    validation_plan = ROOT / "results" / "validation_plan.json"
    if not development_lock.is_file() or not validation_plan.is_file():
        raise FileNotFoundError("desenvolvimento ainda não foi congelado")
    lock_payload = json.loads(development_lock.read_text(encoding="utf-8"))
    if (
        lock_payload.get("status") != "locked_after_development"
        or lock_payload.get("protocol_sha256") != development_gate["protocol_sha256"]
        or lock_payload.get("validation_plan_sha256") != sha256(validation_plan)
    ):
        raise ValueError("lock de desenvolvimento divergente")

    files = [
        Path(__file__),
        ROOT / "stage_evaluator.py",
        ROOT / "run_validation.py",
        ROOT / "lock_after_validation.py",
        ROOT / "confirmation_statistics.py",
        ROOT / "confirmation_controls.py",
        ROOT / "predictive_models.py",
        ROOT / "run_confirmation.py",
        ROOT / "stage_gate.py",
        ROOT / "tests" / "test_stage_evaluator.py",
        ROOT / "tests" / "test_confirmation_statistics.py",
        ROOT / "tests" / "test_confirmation_controls.py",
        ROOT / "tests" / "test_predictive_models.py",
        ROOT / "tests" / "test_stage_gate.py",
        development_lock,
        validation_plan,
        ROOT / "results" / "development_candidate_catalog.json",
    ]
    frozen = {
        "status": "code_locked_before_validation",
        "protocol_sha256": development_gate["protocol_sha256"],
        "development_lock_sha256": sha256(development_lock),
        "validation_plan_sha256": sha256(validation_plan),
        "files_sha256": {
            str(path.relative_to(ROOT)): sha256(path) for path in files
        },
        "runtime": {
            "python": platform.python_version(),
            "numpy": __import__("numpy").__version__,
            "scipy": __import__("scipy").__version__,
            "scikit_learn": __import__("sklearn").__version__,
        },
        "validation_values_accessed_before_lock": False,
        "confirmation_values_accessed_before_lock": False,
    }
    output = ROOT / "config" / "frozen_before_validation.json"
    output.write_text(
        json.dumps(frozen, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(frozen, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
