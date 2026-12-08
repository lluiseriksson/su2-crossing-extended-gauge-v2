"""Pytest suite for ARR-2026-0JTZHGRV1C8G98TM (v2) exact verification."""
from __future__ import annotations

import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "src"))

import ast_zero_float_audit  # noqa: E402
import exact_verify  # noqa: E402


def test_ast_zero_float_audit_passes() -> None:
    errors = ast_zero_float_audit.run_audit(REPO_ROOT)
    assert errors == [], f"Zero-float AST violations: {errors}"


def test_suite1_quotient_and_witness_W1() -> None:
    res = exact_verify.suite1_quotient_and_witness_W1()
    assert res["status"] == "pass"
    assert res["skein_lhs"] == res["skein_rhs"]


def test_suite2_suN_skein_obstruction_W2() -> None:
    res = exact_verify.suite2_suN_skein_obstruction()
    assert res["status"] == "pass"
    assert res["diagonal_family"]["N=2"]["defect"] == "0"
    assert res["diagonal_family"]["N=3"]["defect"] == "16/9"
    assert res["diagonal_family"]["N=4"]["defect"] == "2"


def test_suite3_cross_trichotomy_W3() -> None:
    res = exact_verify.suite3_cross_observable_trichotomy()
    assert res["status"] == "pass"
    assert res["W_cross"] == res["W_cross_vertex"]
    assert res["W_cross_odd_defect"] != "0"
    assert res["W_cross_even_defect"] != "0"


def test_suite4_differential_lift_W4() -> None:
    res = exact_verify.suite4_differential_lift_and_witness_W4()
    assert res["status"] == "pass"
    assert res["bare_mixed_W4"] == res["twisted_pushforward"]
    assert res["off_slice_gap"] != "0"


def test_suite5_haar_5design_and_pairings_W5() -> None:
    res = exact_verify.suite5_haar_5design_and_pairings()
    assert res["status"] == "pass"
    assert res["bt24_exact_monomials_deg_le_5"] == 126
    assert res["deg6_boundary_gap"] == "1/64"
    assert res["int_Wrev_M12"] == "-3/32"
    assert res["int_Wrev_bareMixed"] == "0"


def test_suite6_character_convolution_W6() -> None:
    res = exact_verify.suite6_character_convolution_and_heat_kernel()
    assert res["status"] == "pass"
    assert res["full_4param_pairs_verified"] == 9
    assert res["all_pairs_n_m_le_4_verified"] == 25
    assert res["alternating_area_derivative"] == "0"
