"""AST-based Zero-Float Audit for ARR-2026-0JTZHGRV1C8G98TM (v2).

Scans all Python source and test files under src/ and tests/ to verify that
no floating-point literals, float() casts, symbolic float approximations
(.evalf, sympy.N), numpy floats, or floating-point math calls appear in the
verification codebase.
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_CALLS = {
    "float",
    "evalf",
    "N",
    "float32",
    "float64",
    "sin",
    "cos",
    "tan",
    "exp",
    "log",
    "sqrt",
    "isclose",
    "allclose",
}

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "decimal"}


def audit_file(path: pathlib.Path) -> list[str]:
    errors: list[str] = []
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            errors.append(f"{path}:{node.lineno}: floating-point literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    errors.append(f"{path}:{node.lineno}: forbidden floating-point import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                errors.append(f"{path}:{node.lineno}: forbidden floating-point import from '{node.module}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden call '{node.func.id}()'")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden method '.{node.func.attr}()'")
    return errors


def run_audit(repo_root: pathlib.Path | None = None) -> list[str]:
    if repo_root is None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
    targets = sorted(
        list((repo_root / "src").glob("*.py")) + list((repo_root / "tests").glob("*.py"))
    )
    all_errors: list[str] = []
    for path in targets:
        all_errors.extend(audit_file(path))
    return all_errors


def main() -> int:
    errors = run_audit()
    if errors:
        print("AST ZERO-FLOAT AUDIT FAILED:")
        for err in errors:
            print(f"  - {err}")
        return 1
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    checked = sorted(
        list((repo_root / "src").glob("*.py")) + list((repo_root / "tests").glob("*.py"))
    )
    print(f"AST ZERO-FLOAT AUDIT PASSED ({len(checked)} files checked, 0 violations).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
