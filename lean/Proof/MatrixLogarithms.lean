/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PolarDecomposition
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # Logarithmic sign reversal of the polar factor in MI-02 -/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The logarithm of the nonsingular inverse negates the logarithm on positive definite matrices. -/
theorem log_matrix_inverse (P : Matrix ι ι ℂ) (hP : P.PosDef) :
    CFC.log P⁻¹ = -CFC.log P := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  have he : P⁻¹ = NormedSpace.exp (-CFC.log P) := by
    calc
      P⁻¹ = (NormedSpace.exp (CFC.log P))⁻¹ :=
        congrArg (fun M : Matrix ι ι ℂ => M⁻¹) (CFC.exp_log P hP.isStrictlyPositive).symm
      _ = _ := by rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_exp]
  rw [he, CFC.log_exp _ IsSelfAdjoint.log.neg]

/-- Unitary conjugation commutes with the logarithm on positive definite matrices. -/
theorem log_unitary_conjugate (U : unitary (Matrix ι ι ℂ))
    (P : Matrix ι ι ℂ) (hP : P.PosDef) :
    CFC.log ((U : Matrix ι ι ℂ) * P * star (U : Matrix ι ι ℂ)) =
      (U : Matrix ι ι ℂ) * CFC.log P * star (U : Matrix ι ι ℂ) := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hf : ContinuousOn Real.log (spectrum ℝ P) := by
    intro x hx
    apply (Real.continuousAt_log ?_).continuousWithinAt
    intro hx0
    subst x
    exact spectrum.zero_notMem ℝ hP.isUnit hx
  have hs : IsSelfAdjoint (φ P) := by
    change star (φ P) = φ P
    rw [← map_star]
    exact congrArg φ hP.isHermitian.eq
  have hh := StarAlgHomClass.map_cfc (R := ℝ) (S := ℂ) φ Real.log P hf
    (by
      change Continuous (fun X : Matrix ι ι ℂ =>
        (U : Matrix ι ι ℂ) * X * star (U : Matrix ι ι ℂ))
      fun_prop) hP.isHermitian hs
  simpa only [CFC.log, φ, Unitary.conjStarAlgAut_apply] using hh.symm

/-- The polar unitary reverses the logarithm of its positive factor. -/
theorem polar_log_sign (V : unitary (Matrix ι ι ℂ))
    (P : Matrix ι ι ℂ) (hP : P.PosDef)
    (h : ((V : Matrix ι ι ℂ) * P) * (V * P) = 1) :
    (V : Matrix ι ι ℂ) * CFC.log P * V = -CFC.log P := by
  have hV := polar_unitary_hermitian_of_involution V P hP h
  have hi := polar_positive_inverse_of_involution V P h
  have hstar : star (V : Matrix ι ι ℂ) = V := hV.eq
  have hl := log_unitary_conjugate V P hP
  rw [hstar, hi, log_matrix_inverse P hP] at hl
  exact hl.symm

end Proof
