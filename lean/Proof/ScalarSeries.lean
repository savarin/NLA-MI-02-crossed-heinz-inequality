/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ScalarConvexFunction
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Nonnegative power-series coefficients for the convex function in MI-02 -/

@[expose] public section

namespace Proof

open Finset Set MeasureTheory
open scoped BigOperators

noncomputable section

/-- The half-binomial coefficient in the square-root expansion. -/
def halfChoose (j : ℕ) : ℝ := Ring.choose (1 / 2 : ℝ) j

/-- The weighted partial sums in the radical factor of `phiPrime`. -/
def radicalSeriesCoeff (m : ℕ) : ℝ := ∑ j ∈ range (m + 1), halfChoose j * (1 / 8 : ℝ) ^ j

/-- The generalized-binomial recurrence at exponent one half. -/
theorem halfChoose_step (j : ℕ) :
    (j + 1 : ℝ) * halfChoose (j + 1) = halfChoose j * ((1 / 2 : ℝ) - j) := by
  have h := Ring.choose_smul_choose (R := ℝ) (1 / 2 : ℝ) (n := j + 1) (k := j) (Nat.le_succ j)
  simpa only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel_left, Ring.choose_one_right, halfChoose] using h

/-- Every half-binomial coefficient has absolute value at most one. -/
theorem abs_halfChoose_le_one (j : ℕ) : |halfChoose j| ≤ 1 := by
  induction j with
  | zero => simp [halfChoose]
  | succ j ih =>
    have hden : 0 < (j : ℝ) + 1 := by positivity
    have hnum : |(1 / 2 : ℝ) - j| ≤ (j : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h := congrArg (fun x : ℝ => |x|) (halfChoose_step j)
    simp only [abs_mul, abs_of_pos hden] at h
    have hbound := mul_le_mul ih hnum (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    rw [one_mul, ← h] at hbound
    have hh : |halfChoose (j + 1)| * ((j : ℝ) + 1) ≤ 1 * ((j : ℝ) + 1) := by
      simpa only [mul_comm, one_mul] using hbound
    exact (mul_le_mul_iff_left₀ hden).mp hh

/-- The partial-sum recurrence. -/
theorem radicalSeriesCoeff_step (m : ℕ) :
    radicalSeriesCoeff (m + 1) = radicalSeriesCoeff m +
      halfChoose (m + 1) * (1 / 8 : ℝ) ^ (m + 1) := by
  exact sum_range_succ _ (m + 1)

/-- Exact geometric bounds keep all the weighted partial sums strictly positive. -/
theorem radicalSeriesCoeff_bounds (m : ℕ) :
    6 / 7 + (1 / 8 : ℝ) ^ m / 7 ≤ radicalSeriesCoeff m ∧
      radicalSeriesCoeff m ≤ 8 / 7 - (1 / 8 : ℝ) ^ m / 7 := by
  induction m with
  | zero => norm_num [radicalSeriesCoeff, halfChoose]
  | succ m ih =>
    have hcn := abs_le.mp (abs_halfChoose_le_one (m + 1))
    have hlo := mul_le_mul_of_nonneg_right hcn.1
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (m + 1))
    have hhi := mul_le_mul_of_nonneg_right hcn.2
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (m + 1))
    rw [radicalSeriesCoeff_step]
    rw [pow_succ] at hlo hhi ⊢
    constructor <;> nlinarith [ih.1, ih.2]

/-- Positivity of the radical expansion's coefficients. -/
theorem radicalSeriesCoeff_pos (m : ℕ) : 0 < radicalSeriesCoeff m := by
  have h := (radicalSeriesCoeff_bounds m).1
  have hpow : 0 ≤ (1 / 8 : ℝ) ^ m := by positivity
  linarith

/-- A uniform bound used to prove absolute convergence. -/
theorem radicalSeriesCoeff_le (m : ℕ) : radicalSeriesCoeff m ≤ 8 / 7 := by
  have h := (radicalSeriesCoeff_bounds m).2
  have hpow : 0 ≤ (1 / 8 : ℝ) ^ m := by positivity
  linarith

/-- The half-binomial series equals the square-root factor on the interval of use. -/
theorem halfChoose_hasSum {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    HasSum (fun j : ℕ => halfChoose j * (v / 4) ^ j) (Real.sqrt (1 + v / 4)) := by
  have hq₀ : 0 ≤ v / 4 := div_nonneg hv.1 (by norm_num)
  have hq : |v / 4| < 1 := by rw [abs_of_nonneg hq₀]; linarith [hv.2]
  have hball : v / 4 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
      (by simpa only [dist_zero_right, Real.norm_eq_abs] using hq)
  have hh := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum_sub hball
  simpa only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, halfChoose, Real.sqrt_eq_rpow] using hh

/-- Absolute convergence of the half-binomial series. -/
theorem halfChoose_summable_norm {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    Summable (fun j : ℕ => ‖halfChoose j * (v / 4) ^ j‖) := by
  have hq₀ : 0 ≤ v / 4 := div_nonneg hv.1 (by norm_num)
  have hq : |v / 4| < 1 := by rw [abs_of_nonneg hq₀]; linarith [hv.2]
  apply Summable.of_nonneg_of_le (fun j => norm_nonneg _)
    (fun j => ?_) (summable_geometric_of_abs_lt_one hq)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hq₀ j)]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (abs_halfChoose_le_one j) (pow_nonneg hq₀ j)

/-- The radical factor has the nonnegative coefficients identified in the paper. -/
theorem radical_factor_hasSum {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    HasSum (fun m : ℕ => radicalSeriesCoeff m * (2 * v) ^ m)
      (Real.sqrt (1 + v / 4) / (1 - 2 * v)) := by
  have hq : |2 * v| < 1 := by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2]
  have hf := halfChoose_summable_norm hv
  have hg : Summable (fun m : ℕ => ‖(2 * v) ^ m‖) := summable_norm_geometric_of_norm_lt_one hq
  have hh := hasSum_sum_range_mul_of_summable_norm hf hg
  rw [(halfChoose_hasSum hv).tsum_eq, (hasSum_geometric_of_abs_lt_one hq).tsum_eq] at hh
  convert hh using 1
  · funext m
    rw [radicalSeriesCoeff, sum_mul]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [show v / 4 = (1 / 8 : ℝ) * (2 * v) by ring, mul_pow (1 / 8 : ℝ) (2 * v) j]
    calc
      _ = halfChoose j * (1 / 8 : ℝ) ^ j * ((2 * v) ^ j * (2 * v) ^ (m - j)) := by
        rw [← pow_add, Nat.add_sub_of_le hjm]
      _ = _ := by ring
  · rw [div_eq_mul_inv]

/-- A continuous summand of the prescribed derivative. -/
def phiDerivativeTerm (m : ℕ) (v : ℝ) : ℝ :=
  (1 + v + 2 * Real.sqrt v * radicalSeriesCoeff m) * (2 * v) ^ m

/-- The derivative has a convergent series of nonnegative summands. -/
theorem phiPrime_hasSum {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    HasSum (fun m : ℕ => phiDerivativeTerm m v) (phiPrime v) := by
  have hq : |2 * v| < 1 := by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2]
  have hh := ((hasSum_geometric_of_abs_lt_one hq).mul_left (1 + v)).add
    ((radical_factor_hasSum hv).mul_left (2 * Real.sqrt v))
  have hrad : Real.sqrt (v * (v + 4)) = 2 * Real.sqrt v * Real.sqrt (1 + v / 4) := by
    rw [show v * (v + 4) = 4 * (v * (1 + v / 4)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul hv.1]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
    rw [h4]
    ring
  convert hh using 1
  · funext m
    unfold phiDerivativeTerm
    ring
  · unfold phiPrime
    rw [hrad]
    ring

/-- A geometric bound uniform on a closed interval below the pole. -/
theorem phiDerivativeTerm_bound (m : ℕ) {s v : ℝ} (hs : s ∈ Icc (0 : ℝ) v) :
    ‖phiDerivativeTerm m s‖ ≤
      (1 + v + 2 * Real.sqrt v * (8 / 7)) * (2 * v) ^ m := by
  have hv₀ : 0 ≤ v := hs.1.trans hs.2
  have hs₀ : 0 ≤ s := hs.1
  have hm₀ := (radicalSeriesCoeff_pos m).le
  have hnum₀ : 0 ≤ 1 + s + 2 * Real.sqrt s * radicalSeriesCoeff m := by positivity
  have hprod := mul_le_mul (Real.sqrt_le_sqrt hs.2) (radicalSeriesCoeff_le m)
    hm₀ (Real.sqrt_nonneg v)
  have hnum : 1 + s + 2 * Real.sqrt s * radicalSeriesCoeff m ≤
      1 + v + 2 * Real.sqrt v * (8 / 7) := by nlinarith [hs.2]
  unfold phiDerivativeTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnum₀ (pow_nonneg (by linarith [hs.1]) m))]
  exact mul_le_mul hnum (pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) m)
    (pow_nonneg (by linarith [hs.1]) m) (by positivity)

/-- Dominated convergence permits integrating the derivative series term by term. -/
theorem phi_hasSum_integrals {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    HasSum (fun m : ℕ => ∫ s in (0 : ℝ)..v, phiDerivativeTerm m s) (phi v) := by
  let C := 1 + v + 2 * Real.sqrt v * (8 / 7)
  have hq : |2 * v| < 1 := by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2]
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m (_ : ℝ) => C * (2 * v) ^ m)
  · intro m
    have hc : Continuous (phiDerivativeTerm m) := by unfold phiDerivativeTerm; fun_prop
    exact hc.aestronglyMeasurable
  · intro m
    filter_upwards with s hs
    have hs' : s ∈ Icc (0 : ℝ) v := by
      rw [Set.uIoc_of_le hv.1] at hs
      exact ⟨hs.1.le, hs.2⟩
    exact phiDerivativeTerm_bound m hs'
  · filter_upwards with s hs
    exact (summable_geometric_of_abs_lt_one hq).mul_left C
  · exact intervalIntegrable_const
  · filter_upwards with s hs
    rw [Set.uIoc_of_le hv.1] at hs
    exact phiPrime_hasSum ⟨hs.1.le, hs.2.trans_lt hv.2⟩

/-- The three nonnegative power terms obtained by integration. -/
def phiSeriesTerm (m : ℕ) (v : ℝ) : ℝ :=
  (2 : ℝ) ^ m / (m + 1) * v ^ (m + 1) +
  (2 : ℝ) ^ m / (m + 2) * v ^ (m + 2) +
  ((2 : ℝ) ^ (m + 1) * radicalSeriesCoeff m) / ((m : ℝ) + 3 / 2) *
    v ^ ((m : ℝ) + 3 / 2)

/-- Integrate one derivative summand as three nonnegative powers. -/
theorem phiDerivativeTerm_integral (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (∫ s in (0 : ℝ)..v, phiDerivativeTerm m s) = phiSeriesTerm m v := by
  let a := (2 : ℝ) ^ m
  let b := (2 : ℝ) ^ (m + 1) * radicalSeriesCoeff m
  let q := (m : ℝ) + 1 / 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h1 : IntervalIntegrable (fun s : ℝ => a * s ^ m) volume 0 v :=
    (continuous_const.mul (continuous_pow m)).intervalIntegrable 0 v
  have h2 : IntervalIntegrable (fun s : ℝ => a * s ^ (m + 1)) volume 0 v :=
    (continuous_const.mul (continuous_pow (m + 1))).intervalIntegrable 0 v
  have h3 : IntervalIntegrable (fun s : ℝ => b * s ^ q) volume 0 v :=
    (continuous_const.mul (Real.continuous_rpow_const hq)).intervalIntegrable 0 v
  have heq : (∫ s in (0 : ℝ)..v, phiDerivativeTerm m s) =
      ∫ s in (0 : ℝ)..v, (a * s ^ m + a * s ^ (m + 1) + b * s ^ q) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    rw [Set.uIoc_of_le hv] at hs
    dsimp only [phiDerivativeTerm, a, b, q]
    rw [Real.rpow_add hs.1 (m : ℝ) (1 / 2), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    simp only [mul_pow, pow_succ]
    ring
  rw [heq, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow,
    integral_rpow (Or.inl (by linarith : -1 < q))]
  have hq1 : q + 1 ≠ 0 := ne_of_gt (by linarith)
  rw [Real.zero_rpow hq1]
  simp only [zero_pow (Nat.succ_ne_zero m), zero_pow (Nat.succ_ne_zero (m + 1)),
    sub_zero, Nat.add_assoc]
  dsimp only [phiSeriesTerm, a, b, q]
  rw [show (m : ℝ) + 1 / 2 + 1 = (m : ℝ) + 3 / 2 by ring]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- The required nonnegative sum of powers represents the normalized convex function. -/
theorem phi_hasSum_powers {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    HasSum (fun m : ℕ => phiSeriesTerm m v) (phi v) := by
  convert phi_hasSum_integrals hv using 1
  funext m
  exact (phiDerivativeTerm_integral m hv.1).symm

/-- Every summand in this representation is nonnegative on the positive half-line. -/
theorem phiSeriesTerm_nonneg (m : ℕ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ phiSeriesTerm m v := by
  have hm : 0 ≤ radicalSeriesCoeff m := (radicalSeriesCoeff_pos m).le
  unfold phiSeriesTerm
  positivity

end
end Proof
