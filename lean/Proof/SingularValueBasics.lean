/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Tactic.Positivity

/-! # Basic matrix singular-value and Ky Fan sum properties -/

@[expose] public section

namespace Proof

open Finset
open scoped BigOperators

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)

/-- Matrix singular values are nonnegative. -/
theorem singularValues_nonneg (i : ℕ) : 0 ≤ singularValues M i := by
  exact (Matrix.toEuclideanLin M).singularValues_nonneg i

/-- Matrix singular values are decreasing. -/
theorem singularValues_antitone : Antitone (singularValues M) := by
  intro i j hij
  exact (Matrix.toEuclideanLin M).singularValues_antitone hij

/-- Entries after the matrix dimension are zero. -/
theorem singularValues_eq_zero_of_dim_le {i : ℕ} (hi : n ≤ i) : singularValues M i = 0 := by
  apply (Matrix.toEuclideanLin M).singularValues_of_finrank_le
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using hi

/-- The empty Ky Fan sum is zero. -/
theorem kyFan_zero : kyFan M 0 = 0 := by
  simp [kyFan, prefixSum]

/-- All Ky Fan sums are nonnegative. -/
theorem kyFan_nonneg (k : ℕ) : 0 ≤ kyFan M k := by
  unfold kyFan prefixSum
  exact sum_nonneg (fun i _ => singularValues_nonneg M i)

/-- Increasing the number of singular values cannot decrease the Ky Fan sum. -/
theorem kyFan_mono : Monotone (kyFan M) := by
  intro k l hkl
  apply sum_le_sum_of_subset_of_nonneg (range_mono hkl)
  intro i hi hik
  exact singularValues_nonneg M i

end Proof
