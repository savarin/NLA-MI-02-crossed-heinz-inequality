/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The convergent scalar resolvent integral for the logarithm -/

@[expose] public section

namespace Proof

open Set Filter MeasureTheory Topology

/-- An antiderivative for the difference of the two scalar resolvents. -/
theorem log_resolvent_antiderivative {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t) - Real.log (r + t))
      ((1 + x)⁻¹ - (r + x)⁻¹) x := by
  have h1 := ((hasDerivAt_id x).const_add 1).log (by linarith : 1 + x ≠ 0)
  have h2 := ((hasDerivAt_id x).const_add r).log (by linarith : r + x ≠ 0)
  simpa only [Pi.sub_def, id_eq, one_div] using h1.sub h2

/-- The antiderivative vanishes at positive infinity. -/
theorem log_resolvent_antiderivative_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ => Real.log (1 + x) - Real.log (r + x)) atTop (𝓝 0) := by
  have hden : Tendsto (fun x : ℝ => r + x) atTop atTop := tendsto_atTop_add_const_left atTop r tendsto_id
  have hratio : Tendsto (fun x : ℝ => 1 + (1 - r) / (r + x)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
  have heq : (fun x : ℝ => Real.log (1 + x) - Real.log (r + x)) =ᶠ[atTop]
      (fun x : ℝ => Real.log (1 + (1 - r) / (r + x))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.log_div (by linarith : 1 + x ≠ 0) (by linarith : r + x ≠ 0)]
    congr 1
    field_simp
    ring
  apply Tendsto.congr' heq.symm
  simpa only [Real.log_one, Function.comp_def] using hlog

/-- Absolute integrability of the scalar logarithmic resolvent difference. -/
theorem log_resolvent_integrableOn {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => (1 + x)⁻¹ - (r + x)⁻¹) (Ioi 0) := by
  by_cases h : 1 ≤ r
  · apply integrableOn_Ioi_deriv_of_nonneg'
      (fun x hx => log_resolvent_antiderivative hr hx) (fun x hx => ?_)
      (log_resolvent_antiderivative_tendsto hr)
    have hx0 : 0 < x := hx
    apply sub_nonneg.mpr
    exact inv_anti₀ (by linarith : 0 < 1 + x) (by linarith)
  · apply integrableOn_Ioi_deriv_of_nonpos'
      (fun x hx => log_resolvent_antiderivative hr hx) (fun x hx => ?_)
      (log_resolvent_antiderivative_tendsto hr)
    have hx0 : 0 < x := hx
    apply sub_nonpos.mpr
    exact inv_anti₀ (by linarith : 0 < r + x) (by linarith)

/-- The scalar logarithm is the improper integral of the resolvent difference. -/
theorem log_eq_integral_resolvent {r : ℝ} (hr : 0 < r) :
    Real.log r = ∫ x : ℝ in Ioi 0, ((1 + x)⁻¹ - (r + x)⁻¹) := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx => log_resolvent_antiderivative hr hx)
    (log_resolvent_integrableOn hr) (log_resolvent_antiderivative_tendsto hr)
  simpa only [add_zero, Real.log_one, zero_sub, neg_neg] using hh.symm

end Proof
