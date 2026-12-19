/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ScalarConvexFunction
public import Mathlib.Tactic.GCongr

/-! # The square-root estimate in the second scalar inequality, paper lines 283–302 -/

@[expose] public section

namespace Proof

noncomputable section

/-- The radical ratio occurring in the scalar chord estimate. -/
def radicalRatio (b : ℝ) : ℝ := Real.sqrt (b * (b + 4)) / (1 + b)

/-- The radical ratio is nonnegative for nonnegative inputs. -/
theorem radicalRatio_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ radicalRatio b := by
  unfold radicalRatio
  exact div_nonneg (Real.sqrt_nonneg _) (by linarith)

/-- Below `1/2`, the radical ratio is at most one. -/
theorem radicalRatio_le_one {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1 / 2) :
    radicalRatio b ≤ 1 := by
  unfold radicalRatio
  apply (div_le_iff₀ (by linarith : 0 < 1 + b)).mpr
  rw [one_mul]
  apply (Real.sqrt_le_iff).mpr
  constructor <;> nlinarith

/-- A square-root upper bound useful when the parameter is small. -/
theorem radicalRatio_le_two_sqrt {b : ℝ} (hb : 0 ≤ b) :
    radicalRatio b ≤ 2 * Real.sqrt b := by
  unfold radicalRatio
  apply (div_le_iff₀ (by linarith : 0 < 1 + b)).mpr
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · rw [mul_pow, mul_pow, Real.sq_sqrt hb]
    nlinarith [pow_nonneg hb 3]

/-- The radical bound can be checked by a polynomial gap. -/
theorem radicalRatio_le_of_gap {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hgap : 0 ≤ ρ ^ 2 * (1 + b) ^ 2 - b * (b + 4)) : radicalRatio b ≤ ρ := by
  unfold radicalRatio
  apply (div_le_iff₀ (by linarith : 0 < 1 + b)).mpr
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith

/-- The polynomial used for `rho >= 2/3` is nonnegative on that entire range. -/
theorem radical_polynomial_nonneg {ρ : ℝ} (hρ : (2 / 3 : ℝ) ≤ ρ) :
    0 ≤ ρ ^ 4 + 4 * ρ ^ 3 + 7 * ρ ^ 2 - 4 := by
  have hρ₀ : 0 ≤ ρ := by linarith
  have h2 : (2 / 3 : ℝ) ^ 2 ≤ ρ ^ 2 := by gcongr
  have h3 : (2 / 3 : ℝ) ^ 3 ≤ ρ ^ 3 := by gcongr
  have h4 : (2 / 3 : ℝ) ^ 4 ≤ ρ ^ 4 := by gcongr
  norm_num at h2 h3 h4
  linarith

/-- The small-radical case for the upper parameter range. -/
theorem radicalRatio_le_rho_of_large {ρ b : ℝ} (hρ : (2 / 3 : ℝ) ≤ ρ)
    (hρ' : ρ < 1) (hb : 0 ≤ b) (hb' : b ≤ ρ ^ 2 / (2 + 2 * ρ)) :
    radicalRatio b ≤ ρ := by
  let c : ℝ := ρ ^ 2 / (2 + 2 * ρ)
  have hρ₀ : 0 ≤ ρ := by linarith
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
  have hpoly := radical_polynomial_nonneg hρ
  have hc_gap : 0 ≤ ρ ^ 2 * (1 + c) ^ 2 - c * (c + 4) := by
    have heq : ρ ^ 2 * (1 + c) ^ 2 - c * (c + 4) =
        ρ ^ 2 * (ρ ^ 4 + 4 * ρ ^ 3 + 7 * ρ ^ 2 - 4) / (4 * (1 + ρ) ^ 2) := by
      dsimp [c]
      field_simp; ring
    rw [heq]
    positivity
  have hdiff : 0 ≤ (c - b) * (4 - 2 * ρ ^ 2 + (1 - ρ ^ 2) * (b + c)) := by
    apply mul_nonneg (sub_nonneg.mpr hb')
    have hp := mul_nonneg (sub_nonneg.mpr hρsq) (add_nonneg hb hc₀)
    linarith
  apply radicalRatio_le_of_gap hb hρ₀
  nlinarith [hdiff]

/-- The full square-root estimate, including the two parameter splits in the paper. -/
theorem radicalRatio_bound {ρ u : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hbhalf : ρ ^ 2 * u / (1 + ρ * u) < 1 / 2) :
    radicalRatio (ρ ^ 2 * u / (1 + ρ * u)) ≤
      ρ + (1 - ρ ^ 2) * u / (1 - u) := by
  let b : ℝ := ρ ^ 2 * u / (1 + ρ * u)
  have hρ₀ : 0 ≤ ρ := hρ.1.le
  have hu₀ : 0 ≤ u := hu.1.le
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have htail : 0 ≤ (1 - ρ ^ 2) * u / (1 - u) := by
    have hr : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    exact div_nonneg (mul_nonneg hr hu₀) (by linarith [hu.2])
  by_cases hsmall : ρ ≤ 2 / 3
  · have hbup : b ≤ ρ ^ 2 * u := by
      apply div_le_self (mul_nonneg (sq_nonneg ρ) hu₀)
      nlinarith
    have hsqrt : Real.sqrt b ≤ ρ * Real.sqrt u := by
      calc
        Real.sqrt b ≤ Real.sqrt (ρ ^ 2 * u) := Real.sqrt_le_sqrt hbup
        _ = ρ * Real.sqrt u := by rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ₀]
    have hv : radicalRatio b ≤ 2 * ρ * Real.sqrt u := by
      have h := radicalRatio_le_two_sqrt hb₀
      nlinarith
    by_cases huquarter : u ≤ 1 / 4
    · have hsq := Real.sq_sqrt hu₀
      have hroot : Real.sqrt u ≤ 1 / 2 := by nlinarith [Real.sqrt_nonneg u]
      have hprod := mul_le_mul_of_nonneg_left hroot hρ₀
      nlinarith
    · have hroot : 2 * Real.sqrt u ≤ 1 + u := by
        nlinarith [sq_nonneg (Real.sqrt u - 1), Real.sq_sqrt hu₀]
      have hprod := mul_le_mul_of_nonneg_left hroot hρ₀
      have hquarter := mul_le_mul_of_nonneg_left (le_of_not_ge huquarter) hρ₀
      have hgap : ρ * (1 - u) ≤ 1 - ρ ^ 2 := by
        have hp := mul_nonneg hρ₀ (sub_nonneg.mpr hsmall)
        nlinarith
      have hlin : ρ * u ≤ (1 - ρ ^ 2) * u / (1 - u) := by
        apply (le_div_iff₀ (by linarith [hu.2] : 0 < 1 - u)).mpr
        have hp := mul_nonneg (sub_nonneg.mpr hgap) hu₀
        nlinarith
      nlinarith
  · have hlarge : (2 / 3 : ℝ) ≤ ρ := le_of_lt (lt_of_not_ge hsmall)
    by_cases huthresh : 1 / (2 + ρ) ≤ u
    · have hden : 0 < 2 + ρ := by linarith
      have huT := (div_le_iff₀ hden).mp huthresh
      have hp := mul_nonneg (by linarith [hρ.2] : 0 ≤ 1 - ρ)
        (by nlinarith [huT] : 0 ≤ (2 + ρ) * u - 1)
      have hR : 1 ≤ ρ + (1 - ρ ^ 2) * u / (1 - u) := by
        have hfrac : 1 - ρ ≤ (1 - ρ ^ 2) * u / (1 - u) := by
          apply (le_div_iff₀ (by linarith [hu.2] : 0 < 1 - u)).mpr
          nlinarith
        linarith
      exact (radicalRatio_le_one hb₀ hbhalf).trans hR
    · have hden : 0 < 2 + ρ := by linarith
      have huT := (le_div_iff₀ hden).mp (le_of_lt (lt_of_not_ge huthresh))
      have hbup : b ≤ ρ ^ 2 / (2 + 2 * ρ) := by
        apply (div_le_div_iff₀ (by positivity : 0 < 1 + ρ * u) (by linarith)).mpr
        have hp := mul_nonneg (sq_nonneg ρ) (by nlinarith [huT] : 0 ≤ 1 - (2 + ρ) * u)
        nlinarith
      have hv := radicalRatio_le_rho_of_large hlarge hρ.2 hb₀ hbup
      linarith

/-- The radical estimate in the exact multiplicative form needed by the scalar chord bound. -/
theorem radical_chord_factor {x ρ : ℝ} (hx : 0 < x) (hxρ : x < ρ) (hρ : ρ < 1) :
    (ρ - x) * (1 + radicalRatio (ρ * rationalF x)) ≤ ρ * (1 + ρ) * (1 - x) := by
  have hρ₀ : 0 < ρ := hx.trans hxρ
  have hxI : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.le, hxρ.trans hρ⟩
  let u : ℝ := x / ρ
  have hu : u ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos hx hρ₀
    · exact (div_lt_one hρ₀).mpr hxρ
  have heq : ρ * u = x := by dsimp [u]; field_simp
  have hb_eq : ρ * rationalF x = ρ ^ 2 * u / (1 + ρ * u) := by
    rw [heq]
    unfold rationalF u
    field_simp
  have hbhalf : ρ ^ 2 * u / (1 + ρ * u) < 1 / 2 := by
    rw [← hb_eq]
    have hle := mul_le_mul_of_nonneg_right hρ.le (rationalF_nonneg hxI.1)
    simp only [one_mul] at hle
    exact hle.trans_lt (rationalF_lt_half hxI)
  have hv := radicalRatio_bound ⟨hρ₀, hρ⟩ hu hbhalf
  rw [← hb_eq] at hv
  have hmul : (radicalRatio (ρ * rationalF x) - ρ) * (1 - u) ≤ (1 - ρ ^ 2) * u :=
    (le_div_iff₀ (by linarith [hu.2] : 0 < 1 - u)).mp (by linarith [hv])
  have hscalar : (1 - u) * (1 + radicalRatio (ρ * rationalF x)) ≤
      (1 + ρ) * (1 - ρ * u) := by nlinarith
  have h := mul_le_mul_of_nonneg_left hscalar hρ₀.le
  have hleft : ρ * ((1 - u) * (1 + radicalRatio (ρ * rationalF x))) =
      (ρ - x) * (1 + radicalRatio (ρ * rationalF x)) := by
    rw [← mul_assoc, mul_sub, mul_one, heq]
  have hright : ρ * ((1 + ρ) * (1 - ρ * u)) = ρ * (1 + ρ) * (1 - x) := by
    rw [heq, mul_assoc]
  rw [hleft, hright] at h
  exact h

end
end Proof
