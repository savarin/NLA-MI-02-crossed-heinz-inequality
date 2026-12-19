/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LogPath
public import Proof.LogMatrixIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Integrable bounds for the differentiated logarithmic resolvent -/

@[expose] public section

namespace Proof

open Matrix Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- A scalar lower spectral bound gives the sharp shifted resolvent norm bound. -/
theorem norm_shifted_resolvent_le {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.PosDef) {a : ℝ} (ha : 0 < a)
    (hlower : ∀ r ∈ spectrum ℝ R, a ≤ r) (x : ℝ) (hx : 0 ≤ x) :
    ‖(R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹‖ ≤ (a + x)⁻¹ := by
  rw [← cfc_shifted_resolvent R hR x hx]
  apply norm_cfc_le (inv_nonneg.mpr (by linarith))
  intro r hr
  have hr0 : 0 < r + x := add_pos_of_pos_of_nonneg (hR.isStrictlyPositive.spectrum_pos hr) hx
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)]
  exact inv_anti₀ (by linarith : 0 < a + x) (by linarith [hlower r hr])

/-- The derivative integrand decays quadratically once a positive spectral lower bound is fixed. -/
theorem norm_logarithmic_derivative_integrand_le {n : ℕ}
    (R G : Matrix (Fin n) (Fin n) ℂ) (hR : R.PosDef) {a C : ℝ} (ha : 0 < a)
    (hlower : ∀ r ∈ spectrum ℝ R, a ≤ r) (hC : ‖R‖ ≤ C) (x : ℝ) (hx : 0 ≤ x) :
    let Q := (R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
    ‖Q * (G * R + R * G) * Q‖ ≤ (2 * ‖G‖ * C) * (a + x)⁻¹ ^ 2 := by
  let Q := (R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
  have hq : ‖Q‖ ≤ (a + x)⁻¹ := norm_shifted_resolvent_le R hR ha hlower x hx
  have hq0 : 0 ≤ (a + x)⁻¹ := inv_nonneg.mpr (by linarith)
  have hC0 : 0 ≤ C := (norm_nonneg R).trans hC
  have hmiddle : ‖G * R + R * G‖ ≤ 2 * ‖G‖ * C := by
    calc
      _ ≤ ‖G‖ * ‖R‖ + ‖R‖ * ‖G‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 2 * ‖G‖ * C := by nlinarith [norm_nonneg G]
  change ‖Q * (G * R + R * G) * Q‖ ≤ _
  calc
    _ ≤ (‖Q‖ * ‖G * R + R * G‖) * ‖Q‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ((a + x)⁻¹ * (2 * ‖G‖ * C)) * (a + x)⁻¹ :=
      mul_le_mul (mul_le_mul hq hmiddle (norm_nonneg _) hq0) hq
        (norm_nonneg Q) (by positivity)
    _ = _ := by ring

/-- This quadratic decay is integrable on the whole nonnegative half-line. -/
theorem logarithmic_derivative_bound_integrable {a C : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => C * (a + x)⁻¹ ^ 2) (Ioi 0) := by
  have h := integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := (0 : ℝ)) (m := a)
    (by norm_num) (by linarith)
  apply (h.const_mul C).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  congr 1
  rw [Real.rpow_neg (by linarith [show 0 < x from hx] : 0 ≤ x + a), Real.rpow_two, inv_pow, add_comm]

/-- The reciprocal of any eigenvalue is bounded by the inverse matrix norm. -/
theorem spectral_inverse_le_norm_inverse {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.PosDef) (r : ℝ) (hr : r ∈ spectrum ℝ R) : r⁻¹ ≤ ‖R⁻¹‖ := by
  have hc : cfc (fun r : ℝ => r⁻¹) R = R⁻¹ := by
    simpa only [add_zero, zero_smul] using cfc_shifted_resolvent R hR 0 le_rfl
  have hh := norm_apply_le_norm_cfc (fun r : ℝ => r⁻¹) R hr
    (continuousOn_matrix_spectrum R hR.1 _) hR.1
  rw [hc, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hR.isStrictlyPositive.spectrum_pos hr))] at hh
  exact hh

/-- Locally along the positive path, both its norm and the reciprocal spectral gap have fixed bounds. -/
theorem logarithmicPath_local_bounds {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) (hR : R.PosDef) (s₀ : ℝ) :
    ∃ (a C : ℝ) (u : Set ℝ), 0 < a ∧ 0 ≤ C ∧ u ∈ nhds s₀ ∧
      ∀ s ∈ u, ‖logarithmicPath G R s‖ ≤ C ∧
        ∀ r ∈ spectrum ℝ (logarithmicPath G R s), a ≤ r := by
  let P := logarithmicPath G R
  let B := ‖(P s₀)⁻¹‖ + 1
  let C := ‖P s₀‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp : ContinuousAt P s₀ := (logarithmicPath_hasDerivAt G R s₀).continuousAt
  have hi : ContinuousAt (fun s => (P s)⁻¹) s₀ :=
    (hasFDerivAt_matrix_inverse (P s₀) (logarithmicPath_posDef G R hG hR s₀).isUnit).continuousAt.comp hp
  have hnear : ∀ᶠ s in nhds s₀, ‖P s‖ < C ∧ ‖(P s)⁻¹‖ < B :=
    (hp.norm.eventually (Iio_mem_nhds (by dsimp [C]; linarith))).and
      (hi.norm.eventually (Iio_mem_nhds (by dsimp [B]; linarith)))
  refine ⟨B⁻¹, C, {s | ‖P s‖ < C ∧ ‖(P s)⁻¹‖ < B}, inv_pos.mpr hB, hC, hnear, ?_⟩
  intro s hs
  refine ⟨hs.1.le, ?_⟩
  intro r hr
  have hr0 := (logarithmicPath_posDef G R hG hR s).isStrictlyPositive.spectrum_pos hr
  have hv := (spectral_inverse_le_norm_inverse (P s)
    (logarithmicPath_posDef G R hG hR s) r hr).trans hs.2.le
  exact (inv_le_comm₀ hB hr0).mpr hv

end Proof
