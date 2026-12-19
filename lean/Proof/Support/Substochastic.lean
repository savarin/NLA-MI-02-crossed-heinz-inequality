/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

-- Adapted from local lean-schatten-norms; source pins and changes: origin.json.
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Algebra.Order.Rearrangement

/-! # Rearrangement for nonnegative substochastic matrices -/

@[expose] public section
namespace MI02.Support
open Finset Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_doublyStochastic_ge (C : Matrix n n ℝ) (hC : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j, C i j ≤ 1) (hcol : ∀ j, ∑ i, C i j ≤ 1) :
    ∃ M : Matrix n n ℝ, M ∈ doublyStochastic ℝ n ∧ ∀ i j, C i j ≤ M i j := by
  let r : n → ℝ := fun i ↦ 1 - ∑ j, C i j
  let d : n → ℝ := fun j ↦ 1 - ∑ i, C i j
  let R : ℝ := ∑ i, r i
  have hr (i : n) : 0 ≤ r i := sub_nonneg.mpr (hrow i)
  have hd (j : n) : 0 ≤ d j := sub_nonneg.mpr (hcol j)
  have hsum : ∑ j, d j = R := by
    simp only [d, R, r, sum_sub_distrib]
    rw [sum_comm]
  have hR : 0 ≤ R := sum_nonneg fun i _ ↦ hr i
  by_cases hz : R = 0
  · refine ⟨C, mem_doublyStochastic_iff_sum.mpr ⟨hC, ?_, ?_⟩, fun _ _ ↦ le_rfl⟩
    · intro i
      have h := single_le_sum (fun j _ ↦ hr j) (mem_univ i)
      change r i ≤ R at h
      dsimp [r] at h
      linarith [hrow i]
    · intro j
      have h := single_le_sum (fun i _ ↦ hd i) (mem_univ j)
      rw [hsum, hz] at h
      dsimp [d] at h
      linarith [hcol j]
  · let M : Matrix n n ℝ := fun i j ↦ C i j + r i * d j / R
    have hRp : 0 < R := lt_of_le_of_ne hR (Ne.symm hz)
    refine ⟨M, mem_doublyStochastic_iff_sum.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j
      exact add_nonneg (hC i j) (div_nonneg (mul_nonneg (hr i) (hd j)) hRp.le)
    · intro i
      change ∑ j, (C i j + r i * d j / R) = 1
      rw [sum_add_distrib, ← sum_div, ← mul_sum, hsum, mul_div_cancel_right₀ _ hz]
      dsimp [r]
      ring
    · intro j
      change ∑ i, (C i j + r i * d j / R) = 1
      rw [sum_add_distrib, ← sum_div, ← sum_mul]
      change (∑ i, C i j) + R * d j / R = 1
      rw [mul_div_cancel_left₀ _ hz]
      dsimp [d]
      ring
    · intro i j
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hr i) (hd j)) hRp.le)

theorem substochastic_rearrangement [LinearOrder n] (C : Matrix n n ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (hrow : ∀ i, ∑ j, C i j ≤ 1)
    (hcol : ∀ j, ∑ i, C i j ≤ 1) (a b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (ha' : Antitone a) (hb' : Antitone b) :
    (∑ i, ∑ j, a i * b j * C i j) ≤ ∑ i, a i * b i := by
  obtain ⟨M, hM, hCM⟩ := exists_doublyStochastic_ge C hC hrow hcol
  obtain ⟨w, hw, hw1, hweq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hperm (σ : Equiv.Perm n) :
      (∑ i, ∑ j, a i * b j * σ.permMatrix ℝ i j) = ∑ i, a i * b (σ i) := by
    simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply]
  calc
    (∑ i, ∑ j, a i * b j * C i j) ≤ ∑ i, ∑ j, a i * b j * M i j := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hCM i j) (mul_nonneg (ha i) (hb j))
    _ = ∑ σ, w σ * (∑ i, a i * b (σ i)) := by
      rw [← hweq]
      calc
        _ = ∑ i, ∑ j, ∑ σ : Equiv.Perm n,
            a i * b j * (w σ * σ.permMatrix ℝ i j) := by
          simp [Matrix.sum_apply, Matrix.smul_apply, mul_sum]
        _ = ∑ i, ∑ σ : Equiv.Perm n, ∑ j,
            a i * b j * (w σ * σ.permMatrix ℝ i j) := by
          apply sum_congr rfl
          intro i _
          exact sum_comm
        _ = ∑ σ : Equiv.Perm n, ∑ i, ∑ j,
            a i * b j * (w σ * σ.permMatrix ℝ i j) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro σ _
          rw [← hperm σ, mul_sum]
          apply sum_congr rfl
          intro i _
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          ring
    _ ≤ ∑ σ, w σ * (∑ i, a i * b i) := by
      apply sum_le_sum
      intro σ _
      exact mul_le_mul_of_nonneg_left ((ha'.monovary hb').sum_mul_comp_perm_le_sum_mul) (hw σ)
    _ = ∑ i, a i * b i := by rw [← sum_mul, hw1, one_mul]

end MI02.Support
