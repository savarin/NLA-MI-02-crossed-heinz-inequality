/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LogDomination
public import Proof.LogResolventBaseline
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating the improper matrix logarithm integral along the positive path -/

@[expose] public section

namespace Proof

open Matrix Set Filter MeasureTheory Topology
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The shifted resolvent is continuous on the whole nonnegative half-line. -/
theorem shifted_resolvent_continuousOn {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.PosDef) : ContinuousOn
      (fun x : ℝ => (R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) (Ici 0) := by
  intro x hx
  have hc : Continuous (fun t : ℝ => R + t • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hi : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹)
      (R + x • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    (hasFDerivAt_matrix_inverse _ (posDef_add_nonneg_identity R hR x hx).isUnit).continuousAt
  have hh := Filter.Tendsto.comp hi (hc.tendsto x)
  change Tendsto (fun t : ℝ => (R + t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)
    (nhdsWithin x (Ici 0)) (nhds ((R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹))
  apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
  simpa only [Function.comp_def] using hh

/-- The logarithmic resolvent integrand is measurable on the integration interval. -/
theorem logarithmic_integrand_aestronglyMeasurable {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : R.PosDef) :
    AEStronglyMeasurable (fun x : ℝ => (1 + x)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro x hx
  have hc : ContinuousAt (fun t : ℝ => (1 + t)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) x :=
    ((continuousAt_const.add continuousAt_id).inv₀ (by change (1 : ℝ) + x ≠ 0; have hx0 : 0 < x := hx; linarith)).smul continuousAt_const
  exact hc.continuousWithinAt.sub ((shifted_resolvent_continuousOn R hR).mono Ioi_subset_Ici_self x hx)

/-- The differentiated resolvent integrand is measurable. -/
theorem logarithmic_derivative_aestronglyMeasurable {n : ℕ}
    (R G : Matrix (Fin n) (Fin n) ℂ) (hR : R.PosDef) :
    AEStronglyMeasurable (fun x : ℝ =>
      (R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * (G * R + R * G) *
        (R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) (volume.restrict (Ioi 0)) :=
  (((shifted_resolvent_continuousOn R hR).mul continuousOn_const).mul
    (shifted_resolvent_continuousOn R hR)).mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi

/-- The differentiated resolvent is absolutely integrable at each point of the path. -/
theorem log_path_derivative_integrableOn {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) (hR : R.PosDef) (s : ℝ) :
    IntegrableOn (fun x : ℝ =>
      (logarithmicPath G R s + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
        (G * logarithmicPath G R s + logarithmicPath G R s * G) *
          (logarithmicPath G R s + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) (Ioi 0) := by
  obtain ⟨a, C, u, ha, _, hu, hb⟩ := logarithmicPath_local_bounds G R hG hR s
  have hs : s ∈ u := mem_of_mem_nhds hu
  apply (logarithmic_derivative_bound_integrable (C := 2 * ‖G‖ * C) ha).mono'
    (logarithmic_derivative_aestronglyMeasurable _ G (logarithmicPath_posDef G R hG hR s))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_logarithmic_derivative_integrand_le _ G (logarithmicPath_posDef G R hG hR s)
    ha (hb s hs).2 (hb s hs).1 x hx.le

/-- Differentiation under the improper logarithmic integral, with local uniform domination proved. -/
theorem matrix_log_path_hasDerivAt {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) (hR : R.PosDef) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => CFC.log (logarithmicPath G R s))
      (∫ x : ℝ in Ioi 0,
        (logarithmicPath G R s₀ + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
          (G * logarithmicPath G R s₀ + logarithmicPath G R s₀ * G) *
            (logarithmicPath G R s₀ + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) s₀ := by
  let P := logarithmicPath G R
  let F := fun s x : ℝ => (1 + x)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) -
    (P s + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
  let F' := fun s x : ℝ => (P s + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
    (G * P s + P s * G) * (P s + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
  obtain ⟨a, C, u, ha, hC, hu, hb⟩ := logarithmicPath_local_bounds G R hG hR s₀
  have hmeas : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall (fun s => logarithmic_integrand_aestronglyMeasurable (P s)
      (logarithmicPath_posDef G R hG hR s))
  have hbound : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ∀ s ∈ u,
      ‖F' s x‖ ≤ (2 * ‖G‖ * C) * (a + x)⁻¹ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro s hs
    exact norm_logarithmic_derivative_integrand_le (P s) G
      (logarithmicPath_posDef G R hG hR s) ha (hb s hs).2 (hb s hs).1 x hx.le
  have hdiff : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ∀ s ∈ u,
      HasDerivAt (F · x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro s _
    exact logarithmic_integrand_hasDerivAt G R hG hR s x hx.le
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F') hu hmeas
    (logarithmic_integrand_integrableOn (P s₀) (logarithmicPath_posDef G R hG hR s₀))
    (logarithmic_derivative_aestronglyMeasurable (P s₀) G (logarithmicPath_posDef G R hG hR s₀))
    hbound (logarithmic_derivative_bound_integrable ha) hdiff
  have heq : (fun s : ℝ => ∫ x : ℝ in Ioi 0, F s x) = (fun s => CFC.log (P s)) := by
    funext s
    exact (matrix_log_eq_integral_resolvent (P s) (logarithmicPath_posDef G R hG hR s)).symm
  rw [heq] at hh
  exact hh.2

end Proof
