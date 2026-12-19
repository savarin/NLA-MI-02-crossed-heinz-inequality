/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Normalization
public import Proof.ScalarConvexFunction

/-! # The rational matrix coordinates agree with the spectral functional calculus -/

@[expose] public section

namespace Proof

open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The denominator is nonzero on the spectrum of a positive semidefinite matrix. -/
theorem one_add_ne_zero_on_spectrum (D : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (x : ℝ) (hx : x ∈ spectrum ℝ D) : 1 + x ≠ 0 := by
  have hx₀ := spectrum_nonneg_of_nonneg hD.nonneg hx
  linarith

/-- The matrix resolvent coordinate is the scalar function `f` applied spectrally. -/
theorem cfc_rationalF (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    cfc rationalF D = matrixF D := by
  unfold rationalF matrixF
  rw [cfc_map_div (fun x : ℝ => x) (fun x : ℝ => 1 + x) D
    (one_add_ne_zero_on_spectrum D hD), cfc_id' ℝ D,
    cfc_const_add 1 (fun x : ℝ => x) D, cfc_id' ℝ D, map_one,
    ← Matrix.nonsing_inv_eq_ringInverse]

/-- The rational matrix target is the scalar function `d` applied spectrally. -/
theorem cfc_rationalD (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    cfc rationalD D = matrixD D := by
  unfold rationalD matrixD
  rw [cfc_map_div (fun x : ℝ => x ^ 2) (fun x : ℝ => 1 + x) D
    (one_add_ne_zero_on_spectrum D hD), cfc_pow (fun x : ℝ => x) 2 D,
    cfc_id' ℝ D, cfc_const_add 1 (fun x : ℝ => x) D, cfc_id' ℝ D, map_one,
    ← Matrix.nonsing_inv_eq_ringInverse]

end Proof
