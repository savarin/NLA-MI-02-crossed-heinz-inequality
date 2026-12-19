/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Proof.PowerReduction
public import Proof.HalfCrossed
public import Proof.CrossedKyFan

/-!
# The crossed-Heinz inequality

Adjoints and the endpoints reduce to `0 < s ≤ 1/2`. There every Ky Fan sum of the crossed
matrix is at most that of `A + B` (`crossed_half_kyFan_le` at `s = 1/2`,
`crossed_lower_kyFan_le` below), and weak majorization of singular values controls every
unitarily invariant norm.
-/

@[expose] public section

namespace Proof

open scoped MatrixOrder ComplexOrder

/-- The catalog's MI-02 target, with unbundled norm laws supplied by the independent boundary. -/
theorem main_theorem {n : ℕ} (hn : 1 ≤ n) (N : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hN : IsUnitarilyInvariantNorm N)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    N (CFC.rpow A t * CFC.rpow B (1 - t) +
      CFC.rpow B t * CFC.rpow A (1 - t)) ≤ N (A + B) := by
  apply crossed_norm_le_of_lowerHalf N hN hA hB ?_ t ht
  intro s hs
  apply norm_le_of_singularValues_weakMajorization N hN
  intro k hk
  rcases eq_or_lt_of_le hs.2 with h | h
  · rw [h]
    exact crossed_half_kyFan_le hA hB k
  · exact crossed_lower_kyFan_le hA hB hs.1 h hk

end Proof
