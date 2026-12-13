"""Executor mínimo dos testes do núcleo matemático."""

from __future__ import annotations

import importlib.util
import inspect
from pathlib import Path


def main() -> int:
    root = Path(__file__).resolve().parent
    executed = 0
    for path in sorted((root / "testes").glob("test_*.py")):
        specification = importlib.util.spec_from_file_location(path.stem, path)
        if specification is None or specification.loader is None:
            raise ImportError(path)
        module = importlib.util.module_from_spec(specification)
        specification.loader.exec_module(module)
        for name, function in inspect.getmembers(module, inspect.isfunction):
            if name.startswith("test_"):
                function()
                executed += 1
    print(f"{executed} testes concluídos")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
