"""Manifesto de proveniência, parâmetros e replay lógico."""

from __future__ import annotations

import hashlib
import os
import platform
import subprocess
import sys
from pathlib import Path
from typing import Any

from .io import file_manifest, sha256


def code_manifest(source_root: Path) -> dict[str, str]:
    return {str(path.relative_to(source_root)): sha256(path) for path in sorted(source_root.rglob("*.py"))}


def build_manifest(dataset_root: Path, analysis_root: Path, config: dict[str, Any], files: list[Path]) -> dict[str, Any]:
    return {
        "run_id": hashlib.sha256((str(config).encode() + os.urandom(16))).hexdigest()[:16],
        "dataset": {"root": str(dataset_root), "files": [file_manifest(path) for path in files]},
        "config": config,
        "code": code_manifest(analysis_root / "src"),
        "environment": {"python": sys.version, "platform": platform.platform(), "numpy": _package_version("numpy"), "scipy": _package_version("scipy"), "sklearn": _package_version("sklearn")},
        "seed": config["random_seed"],
        "execution_assurance": "local_replay_of_downloaded_deidentified_demo; no attestation of source clinical acquisition",
    }


def _package_version(name: str) -> str | None:
    try:
        module = __import__(name)
        return getattr(module, "__version__", None)
    except ImportError:
        return None
