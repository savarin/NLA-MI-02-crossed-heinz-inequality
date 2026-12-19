/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SingularValueBasics
public import Proof.Support.KyFanVariational
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-! # The Ky Fan sums as seminorms, including the zero-length sum -/

@[expose] public section

namespace Proof

variable {n : ℕ}

/-- The triangle inequality for every matrix Ky Fan sum. -/
theorem kyFan_add_le (M N : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    kyFan (M + N) k ≤ kyFan M k + kyFan N k := by
  unfold kyFan prefixSum singularValues
  rw [map_add]
  exact MI02.Support.sum_singularValues_add_le _ _ k

/-- Absolute complex homogeneity of each matrix Ky Fan sum. -/
theorem kyFan_smul (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    kyFan (c • M) k = ‖c‖ * kyFan M k := by
  unfold kyFan prefixSum singularValues
  rw [map_smul]
  exact MI02.Support.sum_singularValues_smul c _ k

/-- Each Ky Fan sum is a seminorm; no positive-length assumption is needed. -/
noncomputable def kyFanSeminorm (k : ℕ) : Seminorm ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun M := kyFan M k
  map_zero' := by simp [kyFan, prefixSum, singularValues]
  add_le' M N := kyFan_add_le M N k
  neg' M := by
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using kyFan_smul (-1) M k
  smul' c M := kyFan_smul c M k

end Proof
