/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ScalarRadicalBound
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The reciprocal chord bound in the second scalar estimate, paper lines 268–281 -/

@[expose] public section

namespace Proof

open Set

noncomputable section

/-- The convex reciprocal lies below its secant on an interval below `1/2`. -/
theorem reciprocal_chord {a b s : ℝ} (hab : a < b) (hb : b < 1 / 2) (hs : s ∈ Icc a b) :
    1 / (1 - 2 * s) ≤ 1 / (1 - 2 * a) +
      (1 / (1 - 2 * b) - 1 / (1 - 2 * a)) * (s - a) / (b - a) := by
  have hda : 0 < 1 - 2 * a := by linarith
  have hdb : 0 < 1 - 2 * b := by linarith
  have hds : 0 < 1 - 2 * s := by linarith [hs.2]
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have heq : 1 / (1 - 2 * a) +
      (1 / (1 - 2 * b) - 1 / (1 - 2 * a)) * (s - a) / (b - a) -
      1 / (1 - 2 * s) = 4 * (s - a) * (b - s) /
        ((1 - 2 * a) * (1 - 2 * b) * (1 - 2 * s)) := by
    field_simp [hda.ne', hdb.ne', hds.ne', hba]; ring
  have hpos : 0 ≤ 4 * (s - a) * (b - s) /
      ((1 - 2 * a) * (1 - 2 * b) * (1 - 2 * s)) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs.1))
        (sub_nonneg.mpr hs.2)
    · positivity
  linarith

/-- Freeze the increasing numerator at the right endpoint and integrate the reciprocal chord. -/
theorem phi_chord_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1 / 2) :
    phi b - phi a ≤ (b - a) * (1 + b + Real.sqrt (b * (b + 4))) *
      (1 / (1 - 2 * a) + 1 / (1 - 2 * b)) / 2 := by
  let A : ℝ := 1 / (1 - 2 * a)
  let B : ℝ := 1 / (1 - 2 * b)
  let N : ℝ := 1 + b + Real.sqrt (b * (b + 4))
  let L : ℝ → ℝ := fun s => A + (B - A) * (s - a) / (b - a)
  let Q : ℝ → ℝ := fun s => N *
    (A * (s - a) + (B - A) * (s - a) ^ 2 / (2 * (b - a)))
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hb₀ : 0 ≤ b := ha.trans hab.le
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hupper (s : ℝ) (hs : s ∈ Icc a b) : phiPrime s ≤ N * L s := by
    have hs₀ : 0 ≤ s := ha.trans hs.1
    have hrad : s * (s + 4) ≤ b * (b + 4) := by nlinarith [hs.2]
    have hnum : 1 + s + Real.sqrt (s * (s + 4)) ≤ N := by
      dsimp [N]
      linarith [Real.sqrt_le_sqrt hrad, hs.2]
    have hds : 0 < 1 - 2 * s := by linarith [hs.2]
    calc
      phiPrime s ≤ N / (1 - 2 * s) := div_le_div_of_nonneg_right hnum hds.le
      _ = N * (1 / (1 - 2 * s)) := by ring
      _ ≤ N * L s := mul_le_mul_of_nonneg_left (reciprocal_chord hab hb hs) hN
  have hQ (s : ℝ) : HasDerivAt Q (N * L s) s := by
    have hsub := (hasDerivAt_id s).sub_const a
    have h := ((hsub.const_mul A).add
      (((hsub.pow 2).const_mul (B - A)).div_const (2 * (b - a)))).const_mul N
    convert h using 1
    · funext t
      rfl
    · dsimp only [L, id_eq]
      norm_num
      field_simp [hba]
      simp
  have hmono : MonotoneOn (fun s => Q s - phi s) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro s hs
      exact ((hQ s).sub (phi_hasDerivAt (lt_of_le_of_lt hs.2 hb))).continuousAt.continuousWithinAt
    · intro s hs
      have hs' : s ∈ Icc a b := interior_subset hs
      have hd := ((hQ s).sub (phi_hasDerivAt (lt_of_le_of_lt hs'.2 hb))).differentiableAt
      exact hd.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Icc a b := interior_subset hs
      change 0 ≤ deriv (Q - phi) s
      rw [((hQ s).sub (phi_hasDerivAt (lt_of_le_of_lt hs'.2 hb))).deriv]
      exact sub_nonneg.mpr (hupper s hs')
  have hbound := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  have hQa : Q a = 0 := by simp [Q]
  have hQb : Q b = (b - a) * N * (A + B) / 2 := by
    dsimp [Q]
    field_simp [hba]; ring
  change Q a - phi a ≤ Q b - phi b at hbound
  rw [hQa, hQb] at hbound
  dsimp only [N, A, B] at hbound
  linarith

/-- The rational coefficient of the chord estimate increases up to `b = f(x)`. -/
theorem rational_chord_coefficient {x b : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hb : 0 ≤ b) (hbf : b ≤ rationalF x) :
    (1 + b) * (1 / (1 - 2 * rationalD x) + 1 / (1 - 2 * b)) / 2 ≤
      (1 + x) / (1 - x) := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have ht : 0 < 1 + 2 * x := by linarith [hx.1]
  have hfd := rationalF_lt_half hx
  have hdd := rationalD_lt_half hx
  have hdf : 0 < 1 - 2 * rationalF x := by linarith
  have hda : 0 < 1 - 2 * rationalD x := by linarith
  have hdb : 0 < 1 - 2 * b := by linarith
  have hinv : 1 / (1 - 2 * b) ≤ 1 / (1 - 2 * rationalF x) :=
    one_div_le_one_div_of_le hdf (by linarith)
  have hsum := add_le_add_left hinv (1 / (1 - 2 * rationalD x))
  have hprod := mul_le_mul (by linarith : 1 + b ≤ 1 + rationalF x) hsum
    (by positivity) (by linarith [rationalF_nonneg hx.1] : 0 ≤ 1 + rationalF x)
  have hmax : (1 + rationalF x) *
      (1 / (1 - 2 * rationalD x) + 1 / (1 - 2 * rationalF x)) / 2 =
      (1 + x) / (1 - x) := by
    have hd : 1 - 2 * rationalD x = (1 - x) * (1 + 2 * x) / (1 + x) := by
      unfold rationalD
      field_simp [hp.ne']; ring
    have hf : 1 - 2 * rationalF x = (1 - x) / (1 + x) := by
      unfold rationalF
      field_simp [hp.ne']; ring
    rw [hd, hf]
    unfold rationalF
    have ht' : 1 + x * 2 ≠ 0 := by nlinarith
    field_simp [hp.ne', hm.ne', ht.ne', ht']
    ring_nf
  rw [← hmax]
  simpa only [add_comm] using div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 2)

/-- The chord estimate simplified to the variables in the second scalar inequality. -/
theorem scalar_chord_bound {x ρ : ℝ} (hx : 0 < x) (hxρ : x < ρ) (hρ : ρ < 1) :
    phi (ρ * rationalF x) - phi (rationalD x) ≤
      x * (ρ - x) / (1 - x) * (1 + radicalRatio (ρ * rationalF x)) := by
  have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨hx.le, hxρ.trans hρ⟩
  have hρ₀ : 0 < ρ := hx.trans hxρ
  let a := rationalD x
  let b := ρ * rationalF x
  have ha₀ : 0 ≤ a := rationalD_nonneg hx.le
  have hb₀ : 0 ≤ b := mul_nonneg hρ₀.le (rationalF_nonneg hx.le)
  have hbf : b ≤ rationalF x := by
    have h := mul_le_mul_of_nonneg_right hρ.le (rationalF_nonneg hx.le)
    simpa only [one_mul] using h
  have hbhalf : b < 1 / 2 := hbf.trans_lt (rationalF_lt_half hxI)
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith [hxI.2]
  have hdiff : b - a = x * (ρ - x) / (1 + x) := by
    dsimp [b, a, rationalD, rationalF]
    field_simp [hp.ne']
  have hab : a < b := by
    have hpos : 0 < x * (ρ - x) / (1 + x) := by positivity
    linarith
  have hN : 1 + b + Real.sqrt (b * (b + 4)) = (1 + b) * (1 + radicalRatio b) := by
    unfold radicalRatio
    field_simp
  have hcoef := rational_chord_coefficient hxI hb₀ hbf
  have hchord := phi_chord_bound ha₀ hab hbhalf
  rw [hN] at hchord
  have hnonneg : 0 ≤ (b - a) * (1 + radicalRatio b) :=
    mul_nonneg (sub_nonneg.mpr hab.le) (by linarith [radicalRatio_nonneg hb₀])
  have hmul := mul_le_mul_of_nonneg_left hcoef hnonneg
  have heq : ((b - a) * (1 + radicalRatio b)) * ((1 + x) / (1 - x)) =
      x * (ρ - x) / (1 - x) * (1 + radicalRatio b) := by
    rw [hdiff]
    field_simp [hp.ne', hm.ne']
  rw [heq] at hmul
  nlinarith [hchord, hmul]

end
end Proof
