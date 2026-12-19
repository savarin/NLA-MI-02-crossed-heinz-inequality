/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SignedDomination

/-!
# The midpoint parameter

The paper obtains `t = 1/2` by continuity (line 145). Here it is proved directly: with
`P = A^(1/2)` and `Q = B^(1/2)`, the identities `A + B ∓ (PQ + QP) = (P ∓ Q)^2` give the
signed domination `-(A+B) ≤ PQ + QP ≤ A + B`, which bounds every Ky Fan sum.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

/-- The crossed Ky Fan bound at `t = 1/2`. -/
theorem crossed_half_kyFan_le {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (k : ℕ) :
    kyFan (CFC.rpow A (1 / 2) * CFC.rpow B (1 - 1 / 2) +
      CFC.rpow B (1 / 2) * CFC.rpow A (1 - 1 / 2)) k ≤ kyFan (A + B) k := by
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12]
  set P := CFC.rpow A (1 / 2) with hPdef
  set Q := CFC.rpow B (1 / 2) with hQdef
  have hPs : P = CFC.sqrt A := by rw [hPdef, CFC.rpow_eq_pow, ← CFC.sqrt_eq_rpow]
  have hQs : Q = CFC.sqrt B := by rw [hQdef, CFC.rpow_eq_pow, ← CFC.sqrt_eq_rpow]
  have hPP : P * P = A := by rw [hPs]; exact CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hQQ : Q * Q = B := by rw [hQs]; exact CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hPh : Pᴴ = P := by rw [hPs]; exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  have hQh : Qᴴ = Q := by rw [hQs]; exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)).star_eq
  have hY : (P * Q + Q * P).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hPh, hQh, add_comm]
  have hW : (A + B).PosSemidef := hA.posSemidef.add hB.posSemidef
  have hupp : P * Q + Q * P ≤ A + B := by
    rw [Matrix.le_iff]
    have h : A + B - (P * Q + Q * P) = (P - Q)ᴴ * (P - Q) := by
      rw [conjTranspose_sub, hPh, hQh, ← hPP, ← hQQ, sub_mul, mul_sub, mul_sub]
      abel
    rw [h]
    exact posSemidef_conjTranspose_mul_self _
  have hlow : -(A + B) ≤ P * Q + Q * P := by
    rw [Matrix.le_iff]
    have h : P * Q + Q * P - -(A + B) = (P + Q)ᴴ * (P + Q) := by
      rw [conjTranspose_add, hPh, hQh, ← hPP, ← hQQ, add_mul, mul_add, mul_add]
      abel
    rw [h]
    exact posSemidef_conjTranspose_mul_self _
  exact kyFan_le_of_signed_domination hY hW hlow hupp k

end Proof
