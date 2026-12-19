/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The scalar convex function in MI-02

Paper lines 228–246. Define `phi` by integrating its specified derivative from zero;
this fixes the normalization directly. The nonnegative-series representation remains separate.
-/

@[expose] public section

namespace Proof

open Set MeasureTheory
open scoped Interval

noncomputable section

/-- The rational function `f(x) = x/(1+x)`. -/
def rationalF (x : ℝ) : ℝ := x / (1 + x)

/-- The rational function `d(x) = x²/(1+x)`. -/
def rationalD (x : ℝ) : ℝ := x ^ 2 / (1 + x)

/-- The function `omega(x) = log((1+x)/(1-x))`. -/
def omega (x : ℝ) : ℝ := Real.log ((1 + x) / (1 - x))

/-- The increasing nonnegative weight in both scalar estimates. -/
def beta (x : ℝ) : ℝ := x * (1 + x) / 2

/-- The derivative prescribed by the paper for `0 ≤ v < 1/2`. -/
def phiPrime (v : ℝ) : ℝ := (1 + v + Real.sqrt (v * (v + 4))) / (1 - 2 * v)

/-- The paper's convex function, normalized by `phi 0 = 0`. -/
def phi (v : ℝ) : ℝ := ∫ s in (0 : ℝ)..v, phiPrime s

/-- The two rational functions satisfy `d(x) = x f(x)` identically. -/
theorem rationalD_eq_mul (x : ℝ) : rationalD x = x * rationalF x := by
  unfold rationalD rationalF
  rw [pow_two, mul_div_assoc]

/-- Nonnegativity of `f` on the positive half-line. -/
theorem rationalF_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rationalF x := by
  unfold rationalF
  exact div_nonneg hx (by linarith)

/-- Nonnegativity of `d` on the positive half-line. -/
theorem rationalD_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rationalD x := by
  unfold rationalD
  exact div_nonneg (sq_nonneg x) (by linarith)

/-- `f` is increasing on the nonnegative half-line. -/
theorem rationalF_monotoneOn : MonotoneOn rationalF (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold rationalF
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

/-- `d` is increasing on the nonnegative half-line. -/
theorem rationalD_monotoneOn : MonotoneOn rationalD (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [rationalD_eq_mul, rationalD_eq_mul]
  exact mul_le_mul hxy (rationalF_monotoneOn hx hy hxy) (rationalF_nonneg hx) hy

/-- `f(x) < 1/2` for `0 ≤ x < 1`. -/
theorem rationalF_lt_half {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : rationalF x < 1 / 2 := by
  unfold rationalF
  apply (div_lt_iff₀ (by linarith [hx.1] : 0 < 1 + x)).mpr
  linarith [hx.2]

/-- `d` maps the interval `[0,1)` into `[0,1/2)`. -/
theorem rationalD_lt_half {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : rationalD x < 1 / 2 := by
  unfold rationalD
  apply (div_lt_iff₀ (by linarith [hx.1] : 0 < 1 + x)).mpr
  have hp : 0 < (1 - x) * (1 + 2 * x) :=
    mul_pos (by linarith [hx.2]) (by linarith [hx.1])
  nlinarith

/-- The radical in `phiPrime` simplifies exactly on `d(x)`. -/
theorem sqrt_rationalD {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (rationalD x * (rationalD x + 4)) = x * (x + 2) / (1 + x) := by
  have hden : 1 + x ≠ 0 := ne_of_gt (by linarith)
  have hrad : rationalD x * (rationalD x + 4) = (x * (x + 2) / (1 + x)) ^ 2 := by
    unfold rationalD
    field_simp; ring
  rw [hrad, Real.sqrt_sq (by positivity)]

/-- The derivative matches the final decreasing matrix weights, including `x = 0`. -/
theorem phi_deriv_match {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    phiPrime (rationalD x) = (1 + x) / (1 - x) := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have ht : 0 < 1 + 2 * x := by linarith [hx.1]
  unfold phiPrime
  rw [sqrt_rationalD hx.1]
  have hden : 1 - 2 * rationalD x = (1 - x) * (1 + 2 * x) / (1 + x) := by
    unfold rationalD
    field_simp; ring
  have hnum : 1 + rationalD x + x * (x + 2) / (1 + x) = 1 + 2 * x := by
    unfold rationalD
    field_simp [hp.ne']; ring
  rw [hnum, hden]
  field_simp [hp.ne', hm.ne', ht.ne']

/-- Positivity of the prescribed derivative on its interval of use. -/
theorem phiPrime_nonneg {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) : 0 ≤ phiPrime v := by
  have hv₀ : 0 ≤ v := hv.1
  unfold phiPrime
  exact div_nonneg (by positivity) (by linarith [hv.2])

/-- The prescribed derivative increases on `[0,1/2)`. -/
theorem phiPrime_monotoneOn : MonotoneOn phiPrime (Ico (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hx₀ : 0 ≤ x := hx.1
  have hrad : x * (x + 4) ≤ y * (y + 4) := by nlinarith [hx.1, hy.1]
  have hnum : 1 + x + Real.sqrt (x * (x + 4)) ≤
      1 + y + Real.sqrt (y * (y + 4)) := by linarith [Real.sqrt_le_sqrt hrad]
  have hnum₀ : 0 ≤ 1 + x + Real.sqrt (x * (x + 4)) := by positivity
  have hdx : 0 < 1 - 2 * x := by linarith [hx.2]
  have hdy : 0 < 1 - 2 * y := by linarith [hy.2]
  unfold phiPrime
  apply (div_le_div_iff₀ hdx hdy).mpr
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 - 2 * y ≤ 1 - 2 * x) hnum₀).trans
    (mul_le_mul_of_nonneg_right hnum hdx.le)

/-- The prescribed derivative is continuous away from its pole at `1/2`. -/
theorem phiPrime_continuousAt {v : ℝ} (hv : v < 1 / 2) : ContinuousAt phiPrime v := by
  unfold phiPrime
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · linarith

/-- The normalization in the paper. -/
theorem phi_zero : phi 0 = 0 := by simp [phi]

/-- The derivative formula is measurable on the whole real line, including its totalized pole. -/
theorem measurable_phiPrime : Measurable phiPrime := by
  unfold phiPrime
  fun_prop

/-- The prescribed derivative is integrable on every interval from zero below the pole. -/
theorem phiPrime_intervalIntegrable {v : ℝ} (hv : v < 1 / 2) :
    IntervalIntegrable phiPrime volume 0 v := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hmax : max (0 : ℝ) v < 1 / 2 := max_lt (by norm_num) hv
  exact (phiPrime_continuousAt (lt_of_le_of_lt hx.2 hmax)).continuousWithinAt

/-- The integral definition has exactly the prescribed derivative, including at zero. -/
theorem phi_hasDerivAt {v : ℝ} (hv : v < 1 / 2) : HasDerivAt phi (phiPrime v) v := by
  exact intervalIntegral.integral_hasDerivAt_right (phiPrime_intervalIntegrable hv)
    measurable_phiPrime.stronglyMeasurable.stronglyMeasurableAtFilter (phiPrime_continuousAt hv)

/-- Continuity of the normalized function throughout its interval of use. -/
theorem phi_continuousOn : ContinuousOn phi (Ico (0 : ℝ) (1 / 2)) := by
  intro v hv
  exact (phi_hasDerivAt hv.2).continuousAt.continuousWithinAt

/-- Convexity of the paper's scalar function on the entire interval `[0,1/2)`. -/
theorem phi_convexOn : ConvexOn ℝ (Ico (0 : ℝ) (1 / 2)) phi := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _) phi_continuousOn
  · intro v hv
    have hv' : v ∈ Ioo (0 : ℝ) (1 / 2) := by simpa only [interior_Ico] using hv
    exact (phi_hasDerivAt hv'.2).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : x ∈ Ioo (0 : ℝ) (1 / 2) := by simpa only [interior_Ico] using hx
    have hy' : y ∈ Ioo (0 : ℝ) (1 / 2) := by simpa only [interior_Ico] using hy
    rw [(phi_hasDerivAt hx'.2).deriv, (phi_hasDerivAt hy'.2).deriv]
    exact phiPrime_monotoneOn ⟨hx'.1.le, hx'.2⟩ ⟨hy'.1.le, hy'.2⟩ hxy

/-- The same function is increasing, as required when comparing ordered eigenvalues. -/
theorem phi_monotoneOn : MonotoneOn phi (Ico (0 : ℝ) (1 / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) phi_continuousOn
  · intro v hv
    have hv' : v ∈ Ioo (0 : ℝ) (1 / 2) := by simpa only [interior_Ico] using hv
    exact (phi_hasDerivAt hv'.2).differentiableAt.differentiableWithinAt
  · intro v hv
    have hv' : v ∈ Ioo (0 : ℝ) (1 / 2) := by simpa only [interior_Ico] using hv
    rw [(phi_hasDerivAt hv'.2).deriv]
    exact phiPrime_nonneg ⟨hv'.1.le, hv'.2⟩

/-- Every supporting line of `phi` lies below its graph, including at the endpoint zero. -/
theorem phi_supportingLine {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / 2))
    (hy : y ∈ Ico (0 : ℝ) (1 / 2)) : phiPrime x * (y - x) ≤ phi y - phi x := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have h := phi_convexOn.deriv_le_slope hx hy hxy (phi_hasDerivAt hx.2).differentiableAt
    rw [(phi_hasDerivAt hx.2).deriv, slope_def_field] at h
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp h
  · subst y
    simp
  · have h := phi_convexOn.slope_le_deriv hy hx hyx (phi_hasDerivAt hx.2).differentiableAt
    rw [(phi_hasDerivAt hx.2).deriv, slope_def_field] at h
    have h' := (div_le_iff₀ (sub_pos.mpr hyx)).mp h
    nlinarith

end
end Proof
