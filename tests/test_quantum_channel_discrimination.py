"""Zero-float pytest suite for Exact Quantum Channel Discrimination Geometry."""

from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_quantum_channel_discrimination as vqcd  # noqa: E402


def test_theorem_2_1_amplitude_damping() -> None:
    res = vqcd.verify_theorem_2_1_amplitude_damping()
    assert "ad_watrous_4x4_9x9" in res and "ad_c1_jumps" in res


def test_theorem_3_1_covariant_simplex() -> None:
    res = vqcd.verify_theorem_3_1_covariant_simplex()
    assert "covariant_3tier" in res and "covariant_sign_flip" in res


def test_theorem_4_1_multicopy_rigidity() -> None:
    res = vqcd.verify_theorem_4_1_multicopy_rigidity()
    assert "multicopy_positivity" in res and "multicopy_exact_prior" in res


def test_theorem_5_1_pauli_symplectic_bent() -> None:
    res = vqcd.verify_theorem_5_1_pauli_symplectic_bent()
    assert "qubit_pauli_ceiling" in res and "symplectic_bent_16x16" in res


def test_theorem_6_1_ucd_and_chernoff() -> None:
    res = vqcd.verify_theorem_6_1_ucd_and_chernoff()
    assert "ucd_wh_and_id_wp" in res and "ucd_chernoff_dep_ad" in res


def test_zero_float_ast_clean() -> None:
    assert vqcd.audit_zero_float_ast() == "ZERO_FLOAT_AST_CLEAN"
