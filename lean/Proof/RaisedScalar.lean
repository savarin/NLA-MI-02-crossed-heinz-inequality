/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ScalarEstimates
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-! # The scalar cutoff and logarithmic coordinates in MI-02's raised trace comparison -/

@[expose] public section

namespace Proof

open Set

noncomputable section

/-- The difference after raising both spectral arguments below a cutoff. -/
def raisedGap (θ ρ x : ℝ) : ℝ :=
  phi (rationalF x * max ρ θ) - phi (rationalF x * max x θ)

/-- Raising the scalar argument keeps it in the interval of use. -/
theorem max_mem_Ico {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) :
    max a b ∈ Ico (0 : ℝ) 1 := ⟨ha.1.trans (le_max_left _ _), max_lt ha.2 hb.2⟩

/-- A retained value below the cutoff contributes a nonpositive raised difference. -/
theorem raisedGap_nonpos {θ ρ x : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) 1) (hρ : ρ ≤ θ) : raisedGap θ ρ x ≤ 0 := by
  unfold raisedGap
  rw [max_eq_right hρ]
  apply sub_nonpos.mpr
  have h1 := scaled_rationalF_mem hx hθ
  have h2 := scaled_rationalF_mem hx (max_mem_Ico hx hθ)
  rw [mul_comm θ] at h1
  rw [mul_comm (max x θ)] at h2
  exact phi_monotoneOn h1 h2
    (mul_le_mul_of_nonneg_left (le_max_right x θ) (rationalF_nonneg hx.1))

/-- For retained eigenvalues, raising the target only decreases the scalar difference. -/
theorem raisedGap_le_scalarF {θ ρ x : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (_hρ : ρ ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ico (0 : ℝ) 1) (hretain : θ < ρ) :
    raisedGap θ ρ x ≤ scalarF ρ x := by
  have h1 : rationalD x ∈ Ico (0 : ℝ) (1 / 2) :=
    ⟨rationalD_nonneg hx.1, rationalD_lt_half hx⟩
  have h2 := scaled_rationalF_mem hx (max_mem_Ico hx hθ)
  rw [mul_comm (max x θ)] at h2
  have harg : rationalD x ≤ rationalF x * max x θ := by
    rw [rationalD_eq_mul, mul_comm x]
    exact mul_le_mul_of_nonneg_left (le_max_left x θ) (rationalF_nonneg hx.1)
  have hh := phi_monotoneOn h1 h2 harg
  unfold raisedGap scalarF
  rw [max_eq_left hretain.le, mul_comm (rationalF x) ρ]
  linarith

/-- The first oriented scalar estimate survives spectral raising, with the strict cutoff. -/
theorem raisedGap_le_plus {θ ρ x : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ico (0 : ℝ) 1) :
    raisedGap θ ρ x ≤ if θ < ρ then beta ρ * (omega ρ - omega x) else 0 := by
  split_ifs with h
  · exact (raisedGap_le_scalarF hθ hρ hx h).trans (scalar_plus hx hρ)
  · exact raisedGap_nonpos hθ hx (le_of_not_gt h)

/-- The second oriented scalar estimate survives spectral raising, with the strict cutoff. -/
theorem raisedGap_le_minus {θ ρ x : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ico (0 : ℝ) 1) :
    raisedGap θ ρ x ≤ if θ < ρ then beta ρ * omega x else 0 := by
  split_ifs with h
  · exact (raisedGap_le_scalarF hθ hρ hx h).trans (scalar_minus hx hρ)
  · exact raisedGap_nonpos hθ hx (le_of_not_gt h)

/-- The hyperbolic tangent is increasing on the full real line. -/
theorem tanh_strictMono : StrictMono Real.tanh := by
  intro x y hxy
  apply (Real.artanh_lt_artanh_iff
    ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
    ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩).mp
  simpa only [Real.artanh_tanh] using hxy

/-- `tanh` is nonnegative at nonnegative arguments. -/
theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  simpa only [Real.tanh_zero] using tanh_strictMono.monotone hx

/-- The absolute hyperbolic tangent equals its value on the absolute argument. -/
theorem abs_tanh_eq (x : ℝ) : |Real.tanh x| = Real.tanh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (tanh_nonneg hx)]
  · rw [abs_of_nonpos hx, Real.tanh_neg, abs_of_nonpos]
    have h := tanh_strictMono.monotone hx
    simpa only [Real.tanh_zero] using h

/-- The paper's logarithmic coordinate inverts the absolute hyperbolic tangent. -/
theorem omega_abs_tanh (x : ℝ) : omega |Real.tanh x| = 2 * |x| := by
  have ht : |Real.tanh x| ∈ Icc (-1 : ℝ) 1 :=
    ⟨(by linarith [abs_nonneg (Real.tanh x)]), (Real.abs_tanh_lt_one x).le⟩
  have h := Real.artanh_eq_half_log ht
  rw [abs_tanh_eq, Real.artanh_tanh] at h
  unfold omega
  rw [abs_tanh_eq]
  linarith

/-- The nonnegative half of the cutoff weight. -/
def positiveRaisedWeight (θ x : ℝ) : ℝ :=
  if θ < Real.tanh x then beta (Real.tanh x) else 0

/-- This weight is nonnegative on the nonnegative half-line. -/
theorem positiveRaisedWeight_nonneg (θ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ positiveRaisedWeight θ x := by
  unfold positiveRaisedWeight
  split_ifs
  · exact beta_nonneg (tanh_nonneg hx)
  · exact le_rfl

/-- The strict cutoff preserves monotonicity, including at its jump. -/
theorem positiveRaisedWeight_monotoneOn (θ : ℝ) :
    MonotoneOn (positiveRaisedWeight θ) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have ht := tanh_strictMono.monotone hxy
  unfold positiveRaisedWeight
  split_ifs with hxθ hyθ hyθ
  · exact beta_monotoneOn (tanh_nonneg hx) (tanh_nonneg hy) ht
  · exact False.elim (hyθ (hxθ.trans_le ht))
  · exact beta_nonneg (tanh_nonneg hy)
  · exact le_rfl

/-- The odd cutoff weight appearing in the raised trace proof. -/
def raisedWeight (θ x : ℝ) : ℝ :=
  if 0 ≤ x then positiveRaisedWeight θ x else -positiveRaisedWeight θ (-x)

/-- Its value at the origin vanishes for every permitted cutoff. -/
theorem positiveRaisedWeight_zero {θ : ℝ} (hθ : 0 ≤ θ) : positiveRaisedWeight θ 0 = 0 := by
  simp only [positiveRaisedWeight, Real.tanh_zero, not_lt.mpr hθ, ite_false]

/-- The cutoff weight is odd even at the origin and cutoff equalities. -/
theorem raisedWeight_neg {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    raisedWeight θ (-x) = -raisedWeight θ x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [raisedWeight, neg_nonneg.mpr hx.le, not_le.mpr hx]
  · subst x
    simp [raisedWeight, positiveRaisedWeight_zero hθ]
  · simp [raisedWeight, neg_nonneg, not_le.mpr hx, hx.le]

/-- The odd extension is nondecreasing on all real numbers. -/
theorem raisedWeight_monotone (θ : ℝ) : Monotone (raisedWeight θ) := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := hx.trans hxy
    simp only [raisedWeight, hx, hy, ite_true]
    exact positiveRaisedWeight_monotoneOn θ hx hy hxy
  · by_cases hy : 0 ≤ y
    · simp only [raisedWeight, hx, hy, ite_false, ite_true]
      exact (neg_nonpos.mpr (positiveRaisedWeight_nonneg θ (neg_nonneg.mpr (le_of_not_ge hx)))).trans
        (positiveRaisedWeight_nonneg θ hy)
    · simp only [raisedWeight, hx, hy, ite_false]
      exact neg_le_neg (positiveRaisedWeight_monotoneOn θ
        (neg_nonneg.mpr (le_of_not_ge hy)) (neg_nonneg.mpr (le_of_not_ge hx)) (neg_le_neg hxy))

end
end Proof
