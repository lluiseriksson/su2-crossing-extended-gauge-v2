# Verification Ledger — ARR-2026-0JTZHGRV1C8G98TM (v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization
- File: `lean/SU2CrossingExtendedGauge.lean` (imports `Init.Grind.Ring` only)
- Audit: `lean/AuditAxioms.lean`
- Flags: `lean -DwarningAsError=true`
- Audited declarations: **44** public theorems
- Proof hygiene: `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`.

## 2. AST-Audited Zero-Float Python / SymPy Suite
- AST audit: `python src/ast_zero_float_audit.py` (0 violations across `src/` and `tests/`)
- Exact verifier: `python src/exact_verify.py` (6 suites, generating `data/exact_verification_report.json`)
- Test suite: `pytest -W error -v` (7/7 tests passing)

## 3. Manuscript & Presentation Hygiene
- Zero legacy-archive references (verified 0 legacy-archive strings across all repository files and PDF text)
- Page-1 affiliation: `Independent Researcher, Östersund, Sweden`, `editor@airr.science`
- Page-1 bold vertical left-margin `AIRR.SCIENCE` branding stamp verified.
