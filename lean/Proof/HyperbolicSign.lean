/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MatrixLogarithms
public import Proof.NormalizedProduct
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The polar logarithm and hyperbolic tangent identity in MI-02 -/

@[expose] public section

namespace Proof

open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar Cayley transform of a square is a hyperbolic tangent of a negative logarithm. -/
theorem tanh_neg_log {x : ℝ} (hx : 0 < x) :
    Real.tanh (-Real.log x) = 2 / (1 + x ^ 2) - 1 := by
  rw [Real.tanh_eq, neg_neg, Real.exp_neg, Real.exp_log hx]
  have hd : 1 + x ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hi : x⁻¹ + x ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- Apply the scalar identity spectrally to the positive polar factor. -/
theorem tanh_neg_log_matrix (P : Matrix ι ι ℂ) (hP : P.PosDef) :
    cfc Real.tanh (-CFC.log P) = (2 : ℝ) • (1 + P ^ 2)⁻¹ - 1 := by
  have hsa : IsSelfAdjoint P := hP.isHermitian
  have hlog : ContinuousOn Real.log (spectrum ℝ P) := by
    intro x hx
    exact (Real.continuousAt_log (ne_of_gt (hP.isStrictlyPositive.spectrum_pos hx))).continuousWithinAt
  have htanh : Continuous Real.tanh := by
    have heq : Real.tanh = Real.sinh / Real.cosh :=
      funext (fun x => Real.tanh_eq_sinh_div_cosh x)
    rw [heq]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  have hden : Continuous (fun x : ℝ => 1 + x ^ 2) := by fun_prop
  have hquot : Continuous (fun x : ℝ => 2 / (1 + x ^ 2)) :=
    continuous_const.div hden (fun x => ne_of_gt (by positivity))
  have hcomp := cfc_comp' (p := IsSelfAdjoint) Real.tanh (fun x : ℝ => -Real.log x) P
    htanh.continuousOn hlog.neg hsa
  rw [cfc_neg, ← CFC.log] at hcomp
  rw [← hcomp]
  calc
    _ = cfc (fun x : ℝ => 2 / (1 + x ^ 2) - 1) P := by
      apply cfc_congr
      intro x hx
      exact tanh_neg_log (hP.isStrictlyPositive.spectrum_pos hx)
    _ = _ := by
      rw [cfc_sub (fun x : ℝ => 2 / (1 + x ^ 2)) (fun _ : ℝ => 1) P
          hquot.continuousOn continuousOn_const,
        cfc_map_div (fun _ : ℝ => 2) (fun x : ℝ => 1 + x ^ 2) P
          (fun x _ => ne_of_gt (by positivity)),
        cfc_const_add 1 (fun x : ℝ => x ^ 2) P,
        cfc_pow (fun x : ℝ => x) 2 P, cfc_id' ℝ P,
        cfc_const 2 P, cfc_const 1 P, map_one,
        ← Matrix.nonsing_inv_eq_ringInverse]
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]

/-- The square of the positive polar factor is the Gram matrix of the original matrix. -/
theorem polar_gram_eq (V : unitary (Matrix ι ι ℂ)) (P : Matrix ι ι ℂ)
    (hP : P.IsHermitian) :
    ((V : Matrix ι ι ℂ) * P).conjTranspose * ((V : Matrix ι ι ℂ) * P) = P ^ 2 := by
  have hv : (V : Matrix ι ι ℂ).conjTranspose * (V : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self V
  rw [conjTranspose_mul, hP.eq]
  calc
    _ = P * ((V : Matrix ι ι ℂ).conjTranspose * V) * P := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hv, Matrix.mul_one, pow_two]

/-- The polar logarithm is the `G` in the Cayley transform of `K* K`. -/
theorem polar_cayley_eq_tanh (V : unitary (Matrix ι ι ℂ)) (P : Matrix ι ι ℂ)
    (hP : P.PosDef) :
    (2 : ℝ) • (1 + ((V : Matrix ι ι ℂ) * P).conjTranspose *
      ((V : Matrix ι ι ℂ) * P))⁻¹ - 1 = cfc Real.tanh (-CFC.log P) := by
  rw [polar_gram_eq V P hP.isHermitian, tanh_neg_log_matrix P hP]

/-- The exponential of the negative polar logarithm is the nonsingular inverse. -/
theorem exp_neg_log_matrix (P : Matrix ι ι ℂ) (hP : P.PosDef) :
    NormedSpace.exp (-CFC.log P) = P⁻¹ := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  calc
    _ = (NormedSpace.exp (CFC.log P))⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_exp]
    _ = _ := congrArg (fun M : Matrix ι ι ℂ => M⁻¹) (CFC.exp_log P hP.isStrictlyPositive)

end Proof
