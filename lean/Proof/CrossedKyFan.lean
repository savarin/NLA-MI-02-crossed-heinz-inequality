/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PowerIntegralReduction

/-!
# The crossed Ky Fan bound below the midpoint

Paper lines 128–144. For `0 < t < 1/2`, `q = 1 - t` and `r = t/q`, the matrices `P = A^q`,
`Q = B^q` turn the crossed matrix into `P^r Q + Q^r P`, and `P^(1+r) = A`, `Q^(1+r) = B`.
The integral reduction bounds its Ky Fan sums by `2 ∑ s(C)^(1+r)`, and operator convexity of
`x^(1+r)` bounds these by the Ky Fan sums of `A + B`.
-/

@[expose] public section

namespace Proof

open Matrix Set
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The crossed Ky Fan bound for `0 < s < 1/2`. -/
theorem crossed_lower_kyFan_le {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2) {k : ℕ} (hk : k ≤ n) :
    kyFan (CFC.rpow A s * CFC.rpow B (1 - s) + CFC.rpow B s * CFC.rpow A (1 - s)) k ≤
      kyFan (A + B) k := by
  have hA0 : 0 ≤ A := hA.posSemidef.nonneg
  have hB0 : 0 ≤ B := hB.posSemidef.nonneg
  set q := 1 - s with hqdef
  have hq : 0 < q := by linarith
  set r := s / q with hrdef
  have hr : r ∈ Ioo 0 1 := ⟨div_pos hs0 hq, (div_lt_one hq).mpr (by linarith)⟩
  have hqr : q * r = s := by rw [hrdef]; field_simp
  have hqp : q * (1 + r) = 1 := by rw [mul_add, mul_one, hqr, hqdef]; ring
  have hp : 1 + r ∈ Ioo 1 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  set P := CFC.rpow A q with hPdef
  set Q := CFC.rpow B q with hQdef
  have hP : P.PosSemidef := (show 0 ≤ P from CFC.rpow_nonneg).posSemidef
  have hQ : Q.PosSemidef := (show 0 ≤ Q from CFC.rpow_nonneg).posSemidef
  have hAs : CFC.rpow A s = cfc (fun y : ℝ => y ^ r) P := by
    rw [← CFC.rpow_eq_cfc_real (show 0 ≤ P from hP.nonneg), hPdef, CFC.rpow_eq_pow,
      CFC.rpow_eq_pow, CFC.rpow_rpow_of_exponent_nonneg A q r hq.le hr.1.le hA0, hqr]
  have hBs : CFC.rpow B s = cfc (fun y : ℝ => y ^ r) Q := by
    rw [← CFC.rpow_eq_cfc_real (show 0 ≤ Q from hQ.nonneg), hQdef, CFC.rpow_eq_pow,
      CFC.rpow_eq_pow, CFC.rpow_rpow_of_exponent_nonneg B q r hq.le hr.1.le hB0, hqr]
  have hPA : cfc (fun y : ℝ => y ^ (1 + r)) P = A := by
    rw [← CFC.rpow_eq_cfc_real (show 0 ≤ P from hP.nonneg), hPdef, CFC.rpow_eq_pow,
      CFC.rpow_rpow_of_exponent_nonneg A q (1 + r) hq.le (by linarith [hr.1]) hA0, hqp,
      CFC.rpow_one A hA0]
  have hQB : cfc (fun y : ℝ => y ^ (1 + r)) Q = B := by
    rw [← CFC.rpow_eq_cfc_real (show 0 ≤ Q from hQ.nonneg), hQdef, CFC.rpow_eq_pow,
      CFC.rpow_rpow_of_exponent_nonneg B q (1 + r) hq.le (by linarith [hr.1]) hB0, hqp,
      CFC.rpow_one B hB0]
  rw [hAs, hBs]
  refine (crossed_rpow_kyFan_le hr P Q hP hQ hk).trans ?_
  set C := (1 / 2 : ℂ) • (P + Q) with hCdef
  have hCeq : C = (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q := by rw [hCdef, half_smul_eq, smul_add]
  have hC : C.PosSemidef := by
    rw [hCeq]
    exact midpoint_posSemidef hP hQ
  have hmono : MonotoneOn (fun y : ℝ => y ^ (1 + r)) (Ici 0) :=
    fun x hx y _ hxy => Real.rpow_le_rpow hx hxy (by linarith [hr.1])
  have hsv : ∀ i ∈ Finset.range k,
      singularValues C i ^ (1 + r) ≤ singularValues ((1 / 2 : ℝ) • (A + B)) i := by
    intro i hi
    have hlt : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
    have hmid := singularValues_rpow_midpoint_le hp P Q hP hQ i
    rw [← hCeq, hPA, hQB, ← smul_add] at hmid
    calc singularValues C i ^ (1 + r)
        = singularValues (cfc (fun y : ℝ => y ^ (1 + r)) C) i :=
          (singularValues_cfc_of_monotoneOn hC hmono (fun x hx => Real.rpow_nonneg hx _) hlt).symm
      _ ≤ _ := hmid
  calc 2 * ∑ i ∈ Finset.range k, singularValues C i ^ (1 + r)
      ≤ 2 * ∑ i ∈ Finset.range k, singularValues ((1 / 2 : ℝ) • (A + B)) i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsv) (by norm_num)
    _ = 2 * kyFan ((1 / 2 : ℝ) • (A + B)) k := rfl
    _ = kyFan (A + B) k := by
        rw [kyFan_real_smul (by norm_num)]
        ring

end Proof
