/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SortedSpectrum

/-!
# Singular values of positive semidefinite matrices

For a positive semidefinite matrix the singular values are its decreasing eigenvalues.
The squared singular values of a rectangular matrix are the eigenvalues of its Gram matrix.
The PSD order compares decreasing eigenvalues entrywise (paper line 382).
-/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder

variable {m : ℕ}

/-- Eigenvalues of a symmetric map depend only on the map. -/
theorem isSymmetric_eigenvalues_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {S T : E →ₗ[ℂ] E} (h : S = T)
    (hS : S.IsSymmetric) (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    hS.eigenvalues hn = hT.eigenvalues hn := by
  subst h
  rfl

/-- Changing the dimension witness only recasts the index. -/
theorem isSymmetric_eigenvalues_cast {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {S : E →ₗ[ℂ] E}
    (hS : S.IsSymmetric) {n : ℕ} (hn : Module.finrank ℂ E = n) (j : Fin n) :
    hS.eigenvalues hn j = hS.eigenvalues rfl (Fin.cast hn.symm j) := by
  subst hn
  rfl

/-- Squared singular values of a rectangular matrix are the ordered Gram eigenvalues. -/
theorem sq_singularValues_eq_eigDesc {p : ℕ} (R : Matrix (Fin p) (Fin m) ℂ) {i : ℕ}
    (hi : i < m) :
    (Matrix.toEuclideanLin R).singularValues i ^ 2 =
      eigDesc (isHermitian_conjTranspose_mul_self R) i := by
  have hi' : i < Fintype.card (Fin m) := by simpa using hi
  rw [(Matrix.toEuclideanLin R).sq_singularValues_of_lt finrank_euclideanSpace hi',
    eigDesc_of_lt _ hi']
  unfold Matrix.IsHermitian.eigenvalues₀
  rw [isSymmetric_eigenvalues_congr (T := Matrix.toEuclideanLin (Rᴴ * R)) _ _
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self R))]
  rw [Matrix.toLpLin_mul 2 2 2, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- Singular values of a PSD matrix are its decreasing eigenvalues, including the padding. -/
theorem singularValues_eq_eigDesc {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef) (i : ℕ) :
    singularValues M i = eigDesc hM.1 i := by
  by_cases hi : i < m
  · have hsq := sq_singularValues_eq_eigDesc M hi
    have hMM : Mᴴ * M = cfc (fun x : ℝ => x ^ 2) M := by
      rw [hM.1.eq, ← pow_two]
      exact (cfc_pow_id M 2 hM.1).symm
    rw [eigDesc_congr hMM _ (cfc_isHermitian_finite M _),
      eigDesc_cfc_of_monotoneOn hM.1 (S := Ici 0)
        (fun x hx y _ hxy => pow_le_pow_left₀ hx hxy 2)
        (fun x hx => spectrum_nonneg_of_nonneg hM.nonneg hx) _ hi] at hsq
    have h0 := singularValues_nonneg M i
    have h1 := eigDesc_nonneg hM i
    unfold singularValues at h0 ⊢
    nlinarith [sq_nonneg ((Matrix.toEuclideanLin M).singularValues i - eigDesc hM.1 i),
      sq_nonneg ((Matrix.toEuclideanLin M).singularValues i + eigDesc hM.1 i)]
  · rw [singularValues_eq_zero_of_dim_le M (not_lt.mp hi), eigDesc_of_le hM.1 (not_lt.mp hi)]

/-- Traces of spectral functions of a PSD matrix are sums over its singular values. -/
theorem re_trace_cfc_eq_sum_singularValues {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef)
    (h : ℝ → ℝ) : (cfc h M).trace.re = ∑ i ∈ range m, h (singularValues M i) := by
  simp only [singularValues_eq_eigDesc hM]
  exact re_trace_cfc_eq_sum_eigDesc hM.1 h

/-- The PSD order compares the decreasing eigenvalue lists entrywise. -/
theorem eigDesc_mono {M N : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hMN : M ≤ N) (i : ℕ) : eigDesc hM i ≤ eigDesc hN i := by
  by_cases hi : i < m
  · have hi' : i < Fintype.card (Fin m) := by simpa using hi
    rw [eigDesc_of_lt hM hi', eigDesc_of_lt hN hi']
    unfold Matrix.IsHermitian.eigenvalues₀
    rw [isSymmetric_eigenvalues_cast (isSymmetric_toEuclideanLin_iff.mpr hM),
      isSymmetric_eigenvalues_cast (isSymmetric_toEuclideanLin_iff.mpr hN)]
    apply MI02.Support.eigenvalues_mono_of_quadratic_le
    intro x
    have hpos : (Matrix.toEuclideanLin (N - M)).IsPositive :=
      Matrix.isPositive_toEuclideanLin_iff.mpr (sub_nonneg.mpr hMN).posSemidef
    have h := hpos.re_inner_nonneg_right x
    simp only [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub] at h
    linarith
  · rw [eigDesc_of_le hM (not_lt.mp hi), eigDesc_of_le hN (not_lt.mp hi)]

/-- The PSD order compares singular values of PSD matrices entrywise. -/
theorem singularValues_mono_of_le {M N : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef)
    (hN : N.PosSemidef) (hMN : M ≤ N) (i : ℕ) : singularValues M i ≤ singularValues N i := by
  rw [singularValues_eq_eigDesc hM, singularValues_eq_eigDesc hN]
  exact eigDesc_mono hM.1 hN.1 hMN i

/-- A monotone nonnegative function of a PSD matrix acts on its singular values. -/
theorem singularValues_cfc_of_monotoneOn {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef)
    {g : ℝ → ℝ} (hg : MonotoneOn g (Ici 0)) (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x) {i : ℕ}
    (hi : i < m) : singularValues (cfc g M) i = g (singularValues M i) := by
  have hgM : (cfc g M).PosSemidef := by
    rw [← nonneg_iff_posSemidef]
    exact cfc_nonneg (fun x hx => hg0 x (spectrum_nonneg_of_nonneg hM.nonneg hx))
  rw [singularValues_eq_eigDesc hgM, singularValues_eq_eigDesc hM,
    eigDesc_cfc_of_monotoneOn hM.1 hg (fun x hx => spectrum_nonneg_of_nonneg hM.nonneg hx) _ hi]

end Proof
