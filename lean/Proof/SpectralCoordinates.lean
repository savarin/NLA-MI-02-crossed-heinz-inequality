/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LogMatrixIntegral
public import Proof.SeriesComparison

/-! # Nonnegative powers in a prescribed eigenbasis, including zero eigenvalues -/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Real powers act entrywise in any prescribed positive spectral coordinate system. -/
theorem rpow_realSpectralMap {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℂ))
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (p : ℝ) (hp : 0 ≤ p) :
    CFC.rpow (realSpectralMap U d) p = realSpectralMap U (fun i => d i ^ p) := by
  have hdiag : (diagonal (fun i => (d i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hd i))
  rw [realSpectralMap_apply, rpow_unitary_conjugate U _ hdiag p hp,
    rpow_real_diagonal d hd p hp, realSpectralMap_apply]

/-- Powers of a nonnegative finite spectral function remain in its original eigenbasis. -/
theorem rpow_cfc_nonneg_finite {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) (p : ℝ) (hp : 0 ≤ p) :
    CFC.rpow (cfc f A) p = cfc (fun x : ℝ => f x ^ p) A := by
  rw [cfc_eq_realSpectralMap A hA f, cfc_eq_realSpectralMap A hA (fun x : ℝ => f x ^ p)]
  exact rpow_realSpectralMap hA.eigenvectorUnitary _
    (fun i => hf _ (hA.eigenvalues_mem_spectrum_real i)) p hp

/-- Values of a finite spectral function are bounded by its matrix operator norm. -/
theorem spectral_function_le_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) (i : Fin n) : f (hA.eigenvalues i) ≤ ‖cfc f A‖ := by
  exact (Real.le_norm_self _).trans
    (norm_apply_le_norm_cfc f A (hA.eigenvalues_mem_spectrum_real i)
      (continuousOn_matrix_spectrum A hA f) hA)

end Proof
