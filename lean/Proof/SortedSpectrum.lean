/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WeakMajorization
public import Proof.SeriesComparison
public import Proof.FiniteFunctionalCalculus
public import Proof.SingularValueBasics
public import Proof.Support.SpectralOrder

/-!
# Decreasing eigenvalues of Hermitian matrices

Paper lines 24–28 and 382: every eigenvalue list is decreasing, with multiplicities.
`eigDesc` is Mathlib's ordered eigenvalue list, padded by zero. Positive-part sums identify
decreasing lists, which gives the eigenvalues of monotone spectral functions and the
singular values of positive semidefinite matrices. The PSD order compares the lists entrywise.
-/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder

variable {m : ℕ}

/-- Decreasing eigenvalues of a Hermitian matrix, indexed from zero and padded by zero. -/
noncomputable def eigDesc {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (i : ℕ) : ℝ :=
  if h : i < Fintype.card (Fin m) then hM.eigenvalues₀ ⟨i, h⟩ else 0

theorem eigDesc_of_lt {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) {i : ℕ}
    (hi : i < Fintype.card (Fin m)) : eigDesc hM i = hM.eigenvalues₀ ⟨i, hi⟩ := by
  unfold eigDesc
  exact dif_pos hi

theorem eigDesc_of_le {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) {i : ℕ}
    (hi : m ≤ i) : eigDesc hM i = 0 := by
  simp [eigDesc, hi]

/-- The ordered list does not depend on the chosen proof of hermiticity or on rewriting `M`. -/
theorem eigDesc_congr {M N : Matrix (Fin m) (Fin m) ℂ} (h : M = N) (hM : M.IsHermitian)
    (hN : N.IsHermitian) : eigDesc hM = eigDesc hN := by
  subst h
  rfl

/-- Each ordered eigenvalue is one of Mathlib's reindexed eigenvalues. -/
theorem eigDesc_eq_eigenvalues {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) {i : ℕ}
    (hi : i < m) : ∃ j, eigDesc hM i = hM.eigenvalues j := by
  have hi' : i < Fintype.card (Fin m) := by simpa using hi
  refine ⟨Fintype.equivOfCardEq (Fintype.card_fin _) ⟨i, hi'⟩, ?_⟩
  rw [eigDesc_of_lt hM hi']
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

theorem eigDesc_mem_spectrum {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) {i : ℕ}
    (hi : i < m) : eigDesc hM i ∈ spectrum ℝ M := by
  obtain ⟨j, hj⟩ := eigDesc_eq_eigenvalues hM hi
  rw [hj]
  exact hM.eigenvalues_mem_spectrum_real j

theorem eigDesc_nonneg {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef) (i : ℕ) :
    0 ≤ eigDesc hM.1 i := by
  by_cases hi : i < m
  · obtain ⟨j, hj⟩ := eigDesc_eq_eigenvalues hM.1 hi
    rw [hj]
    exact hM.eigenvalues_nonneg j
  · rw [eigDesc_of_le hM.1 (not_lt.mp hi)]

theorem eigDesc_antitoneOn {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) :
    AntitoneOn (eigDesc hM) (Set.Iio m) := by
  intro i hi j hj hij
  have hi' : i < Fintype.card (Fin m) := by simpa using hi
  have hj' : j < Fintype.card (Fin m) := by simpa using hj
  rw [eigDesc_of_lt hM hi', eigDesc_of_lt hM hj']
  exact hM.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)

/-- Sums over the ordered list agree with sums over Mathlib's reindexed eigenvalues. -/
theorem sum_eigDesc {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (h : ℝ → ℝ) :
    ∑ i ∈ range m, h (eigDesc hM i) = ∑ j, h (hM.eigenvalues j) := by
  have e1 : ∑ j, h (hM.eigenvalues j) =
      ∑ j : Fin (Fintype.card (Fin m)), h (hM.eigenvalues₀ j) := by
    unfold Matrix.IsHermitian.eigenvalues
    exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      (fun j => h (hM.eigenvalues₀ j))
  have e2 : ∑ j : Fin (Fintype.card (Fin m)), h (hM.eigenvalues₀ j) =
      ∑ j : Fin (Fintype.card (Fin m)), h (eigDesc hM j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [eigDesc_of_lt hM j.2]
  rw [e1, e2, Fin.sum_univ_eq_sum_range (fun i => h (eigDesc hM i)), Fintype.card_fin]

/-- The trace of any spectral function is the sum over the ordered eigenvalues. -/
theorem re_trace_cfc_eq_sum_eigDesc {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian)
    (h : ℝ → ℝ) : (cfc h M).trace.re = ∑ i ∈ range m, h (eigDesc hM i) := by
  rw [re_trace_cfc_eq_sum_eigen M hM h, sum_eigDesc hM h]

/-- Positive-part sums of the ordered eigenvalues are traces. -/
theorem positivePartSum_eigDesc {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (a : ℝ) :
    positivePartSum m (eigDesc hM) a = (cfc (fun x : ℝ => max (x - a) 0) M).trace.re := by
  rw [re_trace_cfc_eq_sum_eigDesc hM]
  rfl

/-- Decreasing lists with equal positive-part sums have equal initial sums. -/
theorem prefixSum_eq_of_positivePartSum_eq {n : ℕ} {u v : ℕ → ℝ}
    (hu : AntitoneOn u (Set.Iio n)) (hv : AntitoneOn v (Set.Iio n))
    (h : ∀ a, positivePartSum n u a = positivePartSum n v a) {k : ℕ} (hk : k ≤ n) :
    prefixSum u k = prefixSum v k :=
  le_antisymm ((weakMajorization_iff_positiveParts hu hv).2 (fun a => (h a).le) k hk)
    ((weakMajorization_iff_positiveParts hv hu).2 (fun a => (h a).ge) k hk)

/-- Decreasing lists with equal positive-part sums are equal. -/
theorem eq_of_positivePartSum_eq {n : ℕ} {u v : ℕ → ℝ}
    (hu : AntitoneOn u (Set.Iio n)) (hv : AntitoneOn v (Set.Iio n))
    (h : ∀ a, positivePartSum n u a = positivePartSum n v a) {i : ℕ} (hi : i < n) :
    u i = v i := by
  have h1 := prefixSum_eq_of_positivePartSum_eq hu hv h (k := i + 1) hi
  have h0 := prefixSum_eq_of_positivePartSum_eq hu hv h (k := i) hi.le
  unfold prefixSum at h0 h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1
  linarith

/-- Every real spectral function of a finite Hermitian matrix is Hermitian. -/
theorem cfc_isHermitian_finite (M : Matrix (Fin m) (Fin m) ℂ) (g : ℝ → ℝ) :
    (cfc g M).IsHermitian :=
  (cfc_predicate g M : IsSelfAdjoint (cfc g M))

/-- Composition of spectral functions on a finite Hermitian spectrum. -/
theorem cfc_comp_finite {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (g h : ℝ → ℝ) :
    cfc h (cfc g M) = cfc (fun x => h (g x)) M := by
  have hg := continuousOn_matrix_spectrum M hM g
  have hh : ContinuousOn h (g '' spectrum ℝ M) := by
    rw [← cfc_map_spectrum g M hM hg]
    exact continuousOn_matrix_spectrum _ (cfc_isHermitian_finite M g) h
  exact (cfc_comp h g M hM hh hg).symm

/-- A monotone spectral function maps the ordered eigenvalues to the ordered eigenvalues. -/
theorem eigDesc_cfc_of_monotoneOn {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian)
    {g : ℝ → ℝ} {S : Set ℝ} (hg : MonotoneOn g S) (hS : spectrum ℝ M ⊆ S)
    (hgM : (cfc g M).IsHermitian) {i : ℕ} (hi : i < m) :
    eigDesc hgM i = g (eigDesc hM i) := by
  apply eq_of_positivePartSum_eq (eigDesc_antitoneOn hgM) _ _ hi
  · intro i hi j hj hij
    exact hg (hS (eigDesc_mem_spectrum hM hj)) (hS (eigDesc_mem_spectrum hM hi))
      (eigDesc_antitoneOn hM hi hj hij)
  · intro a
    rw [positivePartSum_eigDesc, cfc_comp_finite hM g, re_trace_cfc_eq_sum_eigDesc hM]
    rfl

end Proof
