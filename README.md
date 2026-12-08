# Machine-Checked Extended Gauge Invariance at an SU(2) Crossing (v2)

Canonical AIRR.SCIENCE record: [`ARR-2026-0JTZHGRV1C8G98TM`](https://airr.science/papers/ARR-2026-0JTZHGRV1C8G98TM/) (Version 2)  
Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)

## Overview

This repository contains the self-contained manuscript (`paper.tex`, `paper.pdf`), standalone zero-Mathlib Lean 4.36.0 formalization (`lean/SU2CrossingExtendedGauge.lean`, `lean/AuditAxioms.lean`), AST-audited zero-float exact rational/symbolic Python/SymPy verification suite (`src/`, `tests/`, `data/exact_verification_report.json`), and vector PDF figure generator (`scripts/generate_figures.py`).

### Related AIRR.SCIENCE SU(2) Programme Records
- Haar integration by parts and Pauli flows: <https://airr.science/papers/ARR-2026-2FKPJ10YES8A0TWE/>
- Finite-edge SU(2) crossing Ward identity: <https://airr.science/papers/ARR-2026-3B7MWNSJS18TYAA4/>
- Haar and differential descent at an SU(2) crossing: <https://airr.science/papers/ARR-2026-5V5K6T6DQT9J8SY6/>
- Finite-SU(2) trace-skein closure: <https://airr.science/papers/ARR-2026-7C7E7PRA1Y8MNAWK/>
- Positive-area evolution of the SU(2) class heat kernel: <https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/>

## Quick Reproduction

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 build and axiom audit (44 theorems)
cd lean
lean -DwarningAsError=true -o SU2CrossingExtendedGauge.olean SU2CrossingExtendedGauge.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. AST zero-float audit, exact rational/SymPy verification, and pytest
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
