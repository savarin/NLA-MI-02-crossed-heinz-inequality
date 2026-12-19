/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RaisedMatrix
public import Proof.TraceCutoffs

/-! # PSD comparisons preceding the positive-part trace estimate -/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Sandwiching by a positive matrix preserves the PSD order. -/
theorem positive_sandwich_mono {n : ℕ} (L A B : Matrix (Fin n) (Fin n) ℂ)
    (hL : L.PosSemidef) (hAB : A ≤ B) : L * A * L ≤ L * B * L := by
  have hh := conjugate_nonneg_of_nonneg (sub_nonneg.mpr hAB) hL.nonneg
  simpa only [Matrix.mul_sub, Matrix.sub_mul, sub_nonneg] using hh

/-- Raising the absolute spectral factor dominates the original absolute sandwich. -/
theorem raised_sandwich_ge_abs {n : ℕ} (L P : Matrix (Fin n) (Fin n) ℂ)
    (hL : L.PosSemidef) (hP : P.IsHermitian) (θ : ℝ) :
    L * cfc (abs : ℝ → ℝ) P * L ≤ L * cfc (fun x : ℝ => max |x| θ) P * L := by
  apply positive_sandwich_mono L _ _ hL
  exact cfc_mono (p := IsSelfAdjoint) (fun x _ => le_max_left |x| θ)
    (continuousOn_matrix_spectrum P hP abs) (continuousOn_matrix_spectrum P hP _)

/-- The same raised sandwich also dominates the cutoff times `L²`. -/
theorem raised_sandwich_ge_cutoff {n : ℕ} (L P : Matrix (Fin n) (Fin n) ℂ)
    (hL : L.PosSemidef) (hP : P.IsHermitian) (θ : ℝ) :
    θ • (L ^ 2) ≤ L * cfc (fun x : ℝ => max |x| θ) P * L := by
  have hc : θ • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ cfc (fun x : ℝ => max |x| θ) P := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      algebraMap_le_cfc (p := IsSelfAdjoint) (fun x : ℝ => max |x| θ) θ P
        (fun x _ => le_max_right |x| θ) (continuousOn_matrix_spectrum P hP _) hP
  have hh := positive_sandwich_mono L _ _ hL hc
  simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, pow_two] using hh

end Proof
