/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ScalarEstimates
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Scalar cutoff identities for MI-02

The scalar cancellation and coverage used in paper lines 363–389. The matrix eigenvalue
comparison is separate; `RaisedMatrix` proves the raised trace inequality.
-/

@[expose] public section

namespace Proof

open Set

/-- Every scalar cutoff below the pole has the form `d(theta)`, with `0 ≤ theta < 1`. -/
theorem rationalD_surjective_Ico {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    ∃ θ ∈ Ico (0 : ℝ) 1, rationalD θ = v := by
  have hc : ContinuousOn rationalD (Icc (0 : ℝ) 1) := by
    unfold rationalD
    apply (continuous_pow 2).continuousOn.div
      (continuous_const.add continuous_id).continuousOn
    intro x hx
    change 1 + x ≠ 0
    linarith [hx.1]
  have hv' : v ∈ Icc (rationalD 0) (rationalD 1) := by
    have h0 : rationalD 0 = 0 := by norm_num [rationalD]
    have h1 : rationalD 1 = 1 / 2 := by norm_num [rationalD]
    rw [h0, h1]
    exact ⟨hv.1, hv.2.le⟩
  obtain ⟨θ, hθ, heq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc hv'
  refine ⟨θ, ⟨hθ.1, lt_of_le_of_ne hθ.2 ?_⟩, heq⟩
  intro hθ1
  have hh : rationalD θ = 1 / 2 := by rw [hθ1]; norm_num [rationalD]
  linarith [hv.2]

/-- The exact positive-part cancellation after evaluating on one eigenvector of `T`. -/
theorem scalar_cutoff_identity {x θ : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hθ : θ ∈ Ico (0 : ℝ) 1) :
    max (phi (θ * rationalF x) - phi (rationalD θ)) 0 +
      phi (max x θ * rationalF x) - phi (θ * rationalF x) =
      max (phi (rationalD x) - phi (rationalD θ)) 0 := by
  have hdx : rationalD x ∈ Ico (0 : ℝ) (1 / 2) :=
    ⟨rationalD_nonneg hx.1, rationalD_lt_half hx⟩
  have hdθ : rationalD θ ∈ Ico (0 : ℝ) (1 / 2) :=
    ⟨rationalD_nonneg hθ.1, rationalD_lt_half hθ⟩
  have ha := scaled_rationalF_mem hx hθ
  rcases le_total θ x with hθx | hxθ
  · have h₁ : rationalD θ ≤ θ * rationalF x := by
      rw [rationalD_eq_mul]
      exact mul_le_mul_of_nonneg_left (rationalF_monotoneOn hθ.1 hx.1 hθx) hθ.1
    have h₂ := rationalD_monotoneOn hθ.1 hx.1 hθx
    have hp₁ := phi_monotoneOn hdθ ha h₁
    have hp₂ := phi_monotoneOn hdθ hdx h₂
    rw [max_eq_left hθx, ← rationalD_eq_mul,
      max_eq_left (sub_nonneg.mpr hp₁), max_eq_left (sub_nonneg.mpr hp₂)]
    ring
  · have h₁ : θ * rationalF x ≤ rationalD θ := by
      rw [rationalD_eq_mul]
      exact mul_le_mul_of_nonneg_left (rationalF_monotoneOn hx.1 hθ.1 hxθ) hθ.1
    have h₂ := rationalD_monotoneOn hx.1 hθ.1 hxθ
    have hp₁ := phi_monotoneOn ha hdθ h₁
    have hp₂ := phi_monotoneOn hdx hdθ h₂
    rw [max_eq_right hxθ, max_eq_right (sub_nonpos.mpr hp₁),
      max_eq_right (sub_nonpos.mpr hp₂)]
    ring

end Proof
