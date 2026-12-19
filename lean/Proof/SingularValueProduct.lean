/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Proof.Support.KyFanProduct

/-! # The Ky Fan product estimate, paper lines 77–85 -/

@[expose] public section

namespace Proof

open scoped BigOperators

/-- The paper's product bound for every Ky Fan initial sum. -/
theorem kyFan_mul_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    kyFan (M * N) k ≤
      ∑ i ∈ Finset.range k, singularValues M i * singularValues N i := by
  unfold kyFan prefixSum singularValues
  rw [Matrix.toLpLin_mul 2 2 2]
  exact MI02.Support.sum_singularValues_comp_le _ _ k

/-- Taking the adjoint preserves the entire matrix singular-value sequence. -/
theorem singularValues_star {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    singularValues (star M) = singularValues M := by
  unfold singularValues
  change (fun i => M.conjTranspose.toEuclideanLin.singularValues i) = _
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    MI02.Support.singularValues_adjoint]

/-- Adjoint invariance of each Ky Fan sum. -/
theorem kyFan_star {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    kyFan (star M) k = kyFan M k := by
  unfold kyFan
  rw [singularValues_star]

end Proof
