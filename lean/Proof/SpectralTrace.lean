/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-!
# Spectral trace expansion for MI-02

The equality expanding the right side of the single-power trace comparison in paper lines 87–114.
This file does not assert the sandwich-power inequality itself.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped BigOperators

variable {n : ℕ}

/-- Expand a diagonal sandwich through an arbitrary complex change-of-basis matrix. -/
theorem trace_diagonal_sandwich (a b : Fin n → ℂ) (W : Matrix (Fin n) (Fin n) ℂ) :
    (diagonal a * W * diagonal b * W.conjTranspose).trace =
      ∑ i, ∑ j, a i * b j * (W i j * star (W i j)) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The same expansion with real diagonal entries and squared absolute overlaps. -/
theorem trace_real_diagonal_sandwich (a b : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℂ) :
    (diagonal (fun i => (a i : ℂ)) * W *
      diagonal (fun j => (b j : ℂ)) * W.conjTranspose).trace =
      ((∑ i, ∑ j, a i * b j * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_diagonal_sandwich]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [show star (W i j) = starRingEnd ℂ (W i j) from rfl,
    RCLike.mul_conj]
  rfl

/-- A trace of two spectral conjugates depends only on their relative basis matrix. -/
theorem trace_spectral_conjugates (a b : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℂ) :
    ((U * diagonal (fun i => (a i : ℂ)) * U.conjTranspose) *
      (V * diagonal (fun j => (b j : ℂ)) * V.conjTranspose)).trace =
      ((∑ i, ∑ j, a i * b j * ‖(U.conjTranspose * V) i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [← trace_real_diagonal_sandwich a b (U.conjTranspose * V), conjTranspose_mul,
    conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

/-- Expand the product of two real continuous functional calculi in the two eigenbases. -/
theorem trace_cfc_mul_eq_overlap (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f A * cfc g B).trace =
      ((∑ i, ∑ j, f (hA.eigenvalues i) * g (hB.eigenvalues j) *
        ‖((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).conjTranspose *
          (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, hB.cfc_eq g]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Function.comp_def, star_eq_conjTranspose]
  exact trace_spectral_conjugates _ _ _ _

/-- Each row of squared entries has total one when `W W* = I`. -/
theorem squared_overlap_row_sum (W : Matrix (Fin n) (Fin n) ℂ)
    (hW : W * W.conjTranspose = 1) (i : Fin n) : ∑ j, ‖W i j‖ ^ 2 = 1 := by
  have hi : ∑ j, W i j * star (W i j) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hW
  have hm (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    change (z * starRingEnd ℂ z).re = ‖z‖ ^ 2
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre := congrArg (Complex.reCLM : ℂ → ℝ) hi
  simpa only [map_sum, Complex.reCLM_apply, hm, Complex.one_re] using hre

/-- Each column of squared entries has total one when `W* W = I`. -/
theorem squared_overlap_col_sum (W : Matrix (Fin n) (Fin n) ℂ)
    (hW : W.conjTranspose * W = 1) (j : Fin n) : ∑ i, ‖W i j‖ ^ 2 = 1 := by
  have h := squared_overlap_row_sum W.conjTranspose (by simpa only [conjTranspose_conjTranspose]) j
  simpa only [conjTranspose_apply, norm_star] using h

/-- Squared spectral overlaps are nonnegative. -/
noncomputable def spectralOverlap (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i j : Fin n) : ℝ :=
  ‖((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).conjTranspose *
    (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) i j‖ ^ 2

/-- Nonnegativity of every spectral overlap weight. -/
theorem spectralOverlap_nonneg (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i j : Fin n) :
    0 ≤ spectralOverlap A B hA hB i j := sq_nonneg _

/-- The eigenbasis overlaps have row sums one, including repeated eigenvalues. -/
theorem spectralOverlap_row_sum (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    ∑ j, spectralOverlap A B hA hB i j = 1 := by
  let W := star hA.eigenvectorUnitary * hB.eigenvectorUnitary
  exact squared_overlap_row_sum (W : Matrix (Fin n) (Fin n) ℂ)
    (by simpa only [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_mul_star_self W) i

/-- The same weights have column sums one. -/
theorem spectralOverlap_col_sum (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin n) :
    ∑ i, spectralOverlap A B hA hB i j = 1 := by
  let W := star hA.eigenvectorUnitary * hB.eigenvectorUnitary
  exact squared_overlap_col_sum (W : Matrix (Fin n) (Fin n) ℂ)
    (by simpa only [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_star_mul_self W) j

end Proof
