/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Weak majorization and positive parts

Supporting facts for MI-02, paper lines 55–75 and 391–413. Every result is about finite
initial segments, including empty segments and ties.
-/

@[expose] public section

namespace Proof

open Finset
open scoped BigOperators

variable {n : ℕ} {u v w : ℕ → ℝ}

/-- A finite initial segment of a decreasing list has a cutoff at any real level. -/
theorem exists_positivePart_cutoff (hu : AntitoneOn u (Set.Iio n)) (a : ℝ) :
    ∃ k ≤ n, (∀ i < k, a ≤ u i) ∧ (∀ i, k ≤ i → i < n → u i ≤ a) := by
  induction n with
  | zero =>
      exact ⟨0, le_rfl, by simp, by simp⟩
  | succ n ih =>
      by_cases hlast : a ≤ u n
      · refine ⟨n + 1, le_rfl, ?_, ?_⟩
        · intro i hi
          exact hlast.trans (hu hi (by simp) (Nat.le_of_lt_succ hi))
        · intro i hi hin
          omega
      · have hu' : AntitoneOn u (Set.Iio n) :=
          hu.mono (Set.Iio_subset_Iio (Nat.le_succ n))
        obtain ⟨k, hk, hhead, htail⟩ := ih hu'
        refine ⟨k, hk.trans (Nat.le_succ n), hhead, ?_⟩
        intro i hki hin
        by_cases hi : i < n
        · exact htail i hki hi
        · have : i = n := by omega
          subst i
          exact le_of_not_ge hlast

/-- A cutoff which separates the entries evaluates the positive-part sum exactly. -/
theorem positivePartSum_eq_at_cutoff {k : ℕ} {a : ℝ} (hk : k ≤ n)
    (hhead : ∀ i < k, a ≤ u i) (htail : ∀ i, k ≤ i → i < n → u i ≤ a) :
    positivePartSum n u a = prefixSum u k - (k : ℝ) * a := by
  unfold positivePartSum prefixSum
  rw [← sum_range_add_sum_Ico (fun i => max (u i - a) 0) hk]
  have hzero : (∑ i ∈ Ico k n, max (u i - a) 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact max_eq_right (sub_nonpos.mpr (htail i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2))
  rw [hzero, add_zero]
  calc
    (∑ i ∈ range k, max (u i - a) 0) = ∑ i ∈ range k, (u i - a) := by
      apply sum_congr rfl
      intro i hi
      exact max_eq_left (sub_nonneg.mpr (hhead i (mem_range.mp hi)))
    _ = (∑ i ∈ range k, u i) - (k : ℝ) * a := by simp [sum_sub_distrib]

/-- Every initial sum is bounded by any positive-part cutoff expression. -/
theorem prefixSum_le_cutoff {k : ℕ} (hkn : n ≤ k) (a : ℝ) :
    prefixSum u n ≤ (n : ℝ) * a + positivePartSum k u a := by
  have hbound : (∑ i ∈ range n, (u i - a)) ≤ positivePartSum k u a := by
    calc
      (∑ i ∈ range n, (u i - a)) ≤ ∑ i ∈ range n, max (u i - a) 0 :=
        by
          apply sum_le_sum
          intro i hi
          exact le_max_left (u i - a) 0
      _ ≤ ∑ i ∈ range k, max (u i - a) 0 :=
        sum_le_sum_of_subset_of_nonneg (range_mono hkn) (fun i _ _ => le_max_right _ _)
  have heq : (∑ i ∈ range n, (u i - a)) = prefixSum u n - (n : ℝ) * a := by
    simp [prefixSum, sum_sub_distrib]
  rw [heq] at hbound
  linarith

/-- Weak majorization controls every sum of positive parts (the lists may have negative entries). -/
theorem weakMajorization_positivePartSum (hu : AntitoneOn u (Set.Iio n))
    (huv : weakMajorization n u v) (a : ℝ) :
    positivePartSum n u a ≤ positivePartSum n v a := by
  obtain ⟨k, hk, hhead, htail⟩ := exists_positivePart_cutoff hu a
  rw [positivePartSum_eq_at_cutoff hk hhead htail]
  have h₁ := huv k hk
  have h₂ := prefixSum_le_cutoff (u := v) hk a
  linarith

/-- Evaluating at the last entry of a nonempty initial segment attains the cutoff bound. -/
theorem prefixSum_eq_cutoff (hu : AntitoneOn u (Set.Iio n)) {k : ℕ} (hk : k + 1 ≤ n) :
    prefixSum u (k + 1) = ((k + 1 : ℕ) : ℝ) * u k + positivePartSum n u (u k) := by
  have hhead : ∀ i < k + 1, u k ≤ u i := by
    intro i hi
    exact hu (lt_of_lt_of_le hi hk) (by simp only [Set.mem_Iio]; omega)
      (Nat.le_of_lt_succ hi)
  have htail : ∀ i, k + 1 ≤ i → i < n → u i ≤ u k := by
    intro i hki hin
    exact hu (by simp only [Set.mem_Iio]; omega) hin (by omega)
  have heq := positivePartSum_eq_at_cutoff hk hhead htail
  linarith

/-- Positive-part comparison implies all initial-sum comparisons when the right list decreases. -/
theorem weakMajorization_of_positivePartSum (hv : AntitoneOn v (Set.Iio n))
    (h : ∀ a : ℝ, positivePartSum n u a ≤ positivePartSum n v a) :
    weakMajorization n u v := by
  intro k hk
  cases k with
  | zero => simp [prefixSum]
  | succ k =>
      have h₁ := prefixSum_le_cutoff (u := u) hk (v k)
      have h₂ := h (v k)
      have h₃ := prefixSum_eq_cutoff hv hk
      linarith

/-- The positive-part criterion for weak majorization of decreasing finite real lists. -/
theorem weakMajorization_iff_positiveParts (hu : AntitoneOn u (Set.Iio n))
    (hv : AntitoneOn v (Set.Iio n)) :
    weakMajorization n u v ↔ ∀ a : ℝ, positivePartSum n u a ≤ positivePartSum n v a := by
  constructor
  · exact fun h a => weakMajorization_positivePartSum hu h a
  · exact weakMajorization_of_positivePartSum hv

/-- Summation by parts transfers initial-sum comparison to decreasing nonnegative weights. -/
theorem weakMajorization_weighted (huv : weakMajorization n u v)
    (hw₀ : ∀ i < n, 0 ≤ w i) (hw : AntitoneOn w (Set.Iio n)) :
    (∑ i ∈ range n, w i * u i) ≤ ∑ i ∈ range n, w i * v i := by
  let w' : ℕ → ℝ := fun i => if i < n then w i else 0
  have hw'₀ : 0 ≤ w' := by
    intro i
    dsimp [w']
    split_ifs with hi
    · exact hw₀ i hi
    · exact le_rfl
  have hw' : AntitoneOn w' (Set.Iio n) := by
    intro i hi j hj hij
    change (if j < n then w j else 0) ≤ (if i < n then w i else 0)
    rw [ite_eq_left (show j < n from hj), ite_eq_left (show i < n from hi)]
    exact hw hi hj hij
  have h := Finset.sum_mul_le_sum_mul_of_sum_range_le huv hw'₀ hw'
  have hleft : (∑ i ∈ range n, u i * w' i) = ∑ i ∈ range n, w i * u i := by
    apply sum_congr rfl
    intro i hi
    simp only [w', ite_eq_left (mem_range.mp hi), mul_comm]
  have hright : (∑ i ∈ range n, v i * w' i) = ∑ i ∈ range n, w i * v i := by
    apply sum_congr rfl
    intro i hi
    simp only [w', ite_eq_left (mem_range.mp hi), mul_comm]
  rw [hleft, hright] at h
  exact h

/-- Supporting lines convert majorization of transformed values into the weighted estimate. -/
theorem weighted_supportingLine_le (φ : ℝ → ℝ)
    (hφ : weakMajorization n (φ ∘ u) (φ ∘ v))
    (hsupport : ∀ i < n, w i * (u i - v i) ≤ φ (u i) - φ (v i)) {k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ range k, w i * u i) ≤ ∑ i ∈ range k, w i * v i := by
  have hbound : (∑ i ∈ range k, w i * (u i - v i)) ≤
      ∑ i ∈ range k, (φ (u i) - φ (v i)) := by
    apply sum_le_sum
    intro i hi
    exact hsupport i (lt_of_lt_of_le (mem_range.mp hi) hk)
  have hsum := hφ k hk
  simp only [prefixSum, Function.comp_apply] at hsum
  simp only [mul_sub, sum_sub_distrib] at hbound
  linarith

/-- Supporting slopes transfer majorization through increasing convex transformations. -/
theorem weakMajorization_map_of_supporting (φ : ℝ → ℝ)
    (huv : weakMajorization n u v) (hw₀ : ∀ i < n, 0 ≤ w i)
    (hw : AntitoneOn w (Set.Iio n))
    (hsupport : ∀ i < n, φ (u i) - φ (v i) ≤ w i * (u i - v i)) :
    weakMajorization n (φ ∘ u) (φ ∘ v) := by
  intro k hk
  have huv' : weakMajorization k u v := fun j hj => huv j (hj.trans hk)
  have hw₀' : ∀ i < k, 0 ≤ w i := fun i hi => hw₀ i (hi.trans_le hk)
  have hw' : AntitoneOn w (Set.Iio k) := hw.mono (Set.Iio_subset_Iio hk)
  have hweighted := weakMajorization_weighted huv' hw₀' hw'
  have hbound : (∑ i ∈ range k, (φ (u i) - φ (v i))) ≤
      ∑ i ∈ range k, w i * (u i - v i) := by
    apply sum_le_sum
    intro i hi
    exact hsupport i ((mem_range.mp hi).trans_le hk)
  simp only [prefixSum, Function.comp_apply]
  simp only [sum_sub_distrib, mul_sub] at hbound
  linarith

/-- Exponentiation transfers logarithmic initial-sum bounds to ordinary initial-sum bounds. -/
theorem weakMajorization_exp (hu : AntitoneOn u (Set.Iio n))
    (huv : weakMajorization n u v) :
    weakMajorization n (Real.exp ∘ u) (Real.exp ∘ v) := by
  apply weakMajorization_map_of_supporting Real.exp huv
    (w := Real.exp ∘ u)
  · intro i hi
    exact (Real.exp_pos _).le
  · intro i hi j hj hij
    exact Real.exp_le_exp.mpr (hu hi hj hij)
  · intro i hi
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v i - u i))
      (Real.exp_pos (u i)).le
    rw [← Real.exp_add] at h
    have heq : u i + (v i - u i) = v i := by ring
    rw [heq] at h
    dsimp only [Function.comp_apply]
    nlinarith

end Proof
