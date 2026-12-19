/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LogTrace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Resolvent identities in the logarithmic path argument -/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonnegative scalar shift of a positive definite matrix remains definite. -/
theorem posDef_add_nonneg_identity (R : Matrix ι ι ℂ) (hR : R.PosDef)
    (x : ℝ) (hx : 0 ≤ x) : (R + x • (1 : Matrix ι ι ℂ)).PosDef :=
  hR.add_posSemidef (Matrix.PosSemidef.one.smul hx)

/-- The left scalar-shifted resolvent identity. -/
theorem shifted_resolvent_mul (R : Matrix ι ι ℂ) (hR : R.PosDef)
    (x : ℝ) (hx : 0 ≤ x) :
    (R + x • (1 : Matrix ι ι ℂ))⁻¹ * R =
      1 - x • (R + x • (1 : Matrix ι ι ℂ))⁻¹ := by
  have h := Matrix.nonsing_inv_mul (R + x • (1 : Matrix ι ι ℂ))
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_nonneg_identity R hR x hx).isUnit)
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h
  exact eq_sub_of_add_eq h

/-- The right scalar-shifted resolvent identity. -/
theorem mul_shifted_resolvent (R : Matrix ι ι ℂ) (hR : R.PosDef)
    (x : ℝ) (hx : 0 ≤ x) :
    R * (R + x • (1 : Matrix ι ι ℂ))⁻¹ =
      1 - x • (R + x • (1 : Matrix ι ι ℂ))⁻¹ := by
  have h := Matrix.mul_nonsing_inv (R + x • (1 : Matrix ι ι ℂ))
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_nonneg_identity R hR x hx).isUnit)
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  exact eq_sub_of_add_eq h

/-- Splitting the differentiated logarithmic resolvent leaves an explicit double commutator. -/
theorem logarithmic_resolvent_split (R G : Matrix ι ι ℂ) (hR : R.PosDef)
    (x : ℝ) (hx : 0 ≤ x) :
    let Q := (R + x • (1 : Matrix ι ι ℂ))⁻¹
    Q * (G * R + R * G) * Q =
      (Q - x • (Q * Q)) * G + G * (Q - x • (Q * Q)) +
        x • matrixComm Q (matrixComm Q G) := by
  let Q := (R + x • (1 : Matrix ι ι ℂ))⁻¹
  have hQR : Q * R = 1 - x • Q := shifted_resolvent_mul R hR x hx
  have hRQ : R * Q = 1 - x • Q := mul_shifted_resolvent R hR x hx
  change Q * (G * R + R * G) * Q = _
  calc
    _ = Q * G * (R * Q) + (Q * R) * G * Q := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Q * G * (1 - x • Q) + (1 - x • Q) * G * Q := by rw [hQR, hRQ]
    _ = _ := by
      simp only [matrixComm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_sub, smul_add, Matrix.mul_assoc]
      module

/-- The scalar weight of the double-commutator trace is nonnegative for every resolvent. -/
theorem logarithmic_resolvent_commutator_nonneg {n : ℕ}
    (R G : Matrix (Fin n) (Fin n) ℂ) (hR : R.PosDef) (hG : G.IsHermitian)
    (b : ℝ → ℝ) (hb : Monotone b) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ x * (cfc b G * matrixComm (R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
      (matrixComm (R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ G)).trace.re := by
  exact mul_nonneg hx (trace_double_commutator_nonneg G _ hG
    (posDef_add_nonneg_identity R hR x hx).inv.isHermitian b hb)

end Proof
