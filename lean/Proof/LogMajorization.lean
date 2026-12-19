/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WeakMajorization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Initial positive products imply the corresponding power-sum comparison -/

@[expose] public section

namespace Proof

open Finset Set
open scoped BigOperators

/-- Taking logarithms and then exponentiating converts initial-product bounds to a sum bound. -/
theorem power_sum_le_of_initial_products {n : ℕ} (u v : ℕ → ℝ)
    (hu : AntitoneOn u (Set.Iio n)) (hu₀ : ∀ i < n, 0 < u i) (hv₀ : ∀ i < n, 0 < v i)
    (p : ℝ) (hp : 0 ≤ p)
    (hprod : ∀ k ≤ n, (∏ i : Fin k, u i.val) ^ p ≤ ∏ i : Fin k, v i.val) :
    (∑ i ∈ range n, u i ^ p) ≤ ∑ i ∈ range n, v i := by
  let a : ℕ → ℝ := fun i => p * Real.log (u i)
  let b : ℕ → ℝ := fun i => Real.log (v i)
  have hmajor : weakMajorization n a b := by
    intro k hk
    have hupos : 0 < ∏ i : Fin k, u i.val :=
      prod_pos (fun i _ => hu₀ i (i.isLt.trans_le hk))
    have hlogs := Real.log_le_log (Real.rpow_pos_of_pos hupos p) (hprod k hk)
    rw [Real.log_rpow hupos p,
      Real.log_prod (fun (i : Fin k) _ => (hu₀ i (i.isLt.trans_le hk)).ne'),
      Real.log_prod (fun (i : Fin k) _ => (hv₀ i (i.isLt.trans_le hk)).ne'), mul_sum] at hlogs
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => p * Real.log (u i)) k,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log (v i)) k] at hlogs
    exact hlogs
  have hanti : AntitoneOn a (Set.Iio n) := by
    intro i hi j hj hij
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hu₀ j hj) (hu hi hj hij)) hp
  have hsum := weakMajorization_exp hanti hmajor n le_rfl
  calc
    (∑ i ∈ range n, u i ^ p) = prefixSum (Real.exp ∘ a) n := by
      apply sum_congr rfl
      intro i hi
      dsimp only [Function.comp_apply, a]
      rw [Real.rpow_def_of_pos (hu₀ i (mem_range.mp hi)) p, mul_comm]
    _ ≤ prefixSum (Real.exp ∘ b) n := hsum
    _ = ∑ i ∈ range n, v i := by
      apply sum_congr rfl
      intro i hi
      exact Real.exp_log (hv₀ i (mem_range.mp hi))

end Proof
