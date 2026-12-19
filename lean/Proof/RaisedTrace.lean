/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RaisedScalar
public import Proof.SeriesComparison
public import Proof.FiniteFunctionalCalculus
public import Proof.LogTraceInequality

/-! # The finite spectral sum in the raised trace argument

`RaisedMatrix` combines these sums with the logarithmic inequality and the spectral trace comparison.
-/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

/-- The retained positive-eigenvalue contribution in paper lines 340–357. -/
def raisedPositiveCost (θ g : ℝ) : ℝ :=
  if 0 ≤ g then 2 * g * positiveRaisedWeight θ g else 0

/-- Both orientations give one formula with the odd cutoff weight. -/
theorem raisedGap_linear_bound {θ x : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) 1) (g : ℝ) :
    raisedGap θ |Real.tanh g| x ≤
      raisedWeight θ g * (-omega x) + raisedPositiveCost θ g := by
  have hρ : |Real.tanh g| ∈ Ico (0 : ℝ) 1 := ⟨abs_nonneg _, Real.abs_tanh_lt_one g⟩
  by_cases hg : 0 ≤ g
  · have hh := raisedGap_le_plus hθ hρ hx
    rw [omega_abs_tanh, abs_of_nonneg hg] at hh
    have habs : |Real.tanh g| = Real.tanh g := abs_of_nonneg (tanh_nonneg hg)
    rw [habs] at hh ⊢
    simp only [raisedWeight, raisedPositiveCost, hg, ite_true, positiveRaisedWeight]
    split_ifs with h
    · rw [ite_eq_left h] at hh
      nlinarith
    · rw [ite_eq_right h] at hh
      simpa only [mul_zero, zero_mul, add_zero] using hh
  · have hn : 0 ≤ -g := neg_nonneg.mpr (le_of_not_ge hg)
    have hh := raisedGap_le_minus hθ hρ hx
    have habs : |Real.tanh g| = Real.tanh (-g) := by
      rw [abs_tanh_eq, abs_of_nonpos (le_of_not_ge hg)]
    rw [habs] at hh ⊢
    simp only [raisedWeight, raisedPositiveCost, hg, ite_false, positiveRaisedWeight]
    split_ifs with h
    · rw [ite_eq_left h] at hh
      nlinarith
    · rw [ite_eq_right h] at hh
      simpa only [neg_zero, zero_mul, add_zero] using hh

/-- Sum the scalar bounds against nonnegative eigenbasis overlaps with column sums one. -/
theorem raised_overlap_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (g : κ → ℝ) (p : ι → κ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Ico (0 : ℝ) 1) (hx : ∀ i, x i ∈ Ico (0 : ℝ) 1)
    (hp : ∀ i j, 0 ≤ p i j) (hcol : ∀ j, ∑ i, p i j = 1) :
    (∑ i, ∑ j, p i j * raisedGap θ |Real.tanh (g j)| (x i)) ≤
      ∑ j, (raisedWeight θ (g j) * (-(∑ i, p i j * omega (x i))) + raisedPositiveCost θ (g j)) := by
  classical
  calc
    _ ≤ ∑ i, ∑ j, p i j *
        (raisedWeight θ (g j) * (-omega (x i)) + raisedPositiveCost θ (g j)) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (raisedGap_linear_bound hθ (hx i) (g j)) (hp i j)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, hcol j, one_mul]
      congr 1
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      ring

/-- Symmetric positive and negative eigenvalues split the retained linear term equally. -/
theorem raisedPositiveCost_pair (θ g : ℝ) :
    raisedPositiveCost θ g + raisedPositiveCost θ (-g) = 2 * raisedWeight θ g * g := by
  rcases lt_trichotomy g 0 with hg | hg | hg
  · simp only [raisedPositiveCost, raisedWeight, not_le.mpr hg,
      neg_nonneg.mpr hg.le, ite_false, ite_true]
    ring
  · subst g
    simp [raisedPositiveCost, raisedWeight]
  · have hn : ¬0 ≤ -g := by linarith
    simp only [raisedPositiveCost, raisedWeight, hg.le, hn, ite_false, ite_true]
    ring

/-- A sign-reversing unitary preserves the trace after reflecting a scalar function. -/
theorem re_trace_cfc_reflect {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℂ))
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian)
    (hV : (V : Matrix (Fin n) (Fin n) ℂ).IsHermitian)
    (hsign : (V : Matrix (Fin n) (Fin n) ℂ) * G * V = -G) (f : ℝ → ℝ) :
    (cfc (fun x : ℝ => f (-x)) G).trace.re = (cfc f G).trace.re := by
  have hh := cfc_unitary_conjugate_finite V G hG f
  rw [show star (V : Matrix (Fin n) (Fin n) ℂ) = V from hV.eq, hsign,
    cfc_neg_argument_finite G hG f] at hh
  have ht := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A.trace.re) hh
  rw [← show (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) V (cfc f G)) =
      (V : Matrix (Fin n) (Fin n) ℂ) * cfc f G * V by
        rw [Unitary.conjStarAlgAut_apply, show star (V : Matrix (Fin n) (Fin n) ℂ) = V from hV.eq],
    trace_unitary_conjugate] at ht
  exact ht

/-- The retained positive spectral contribution is exactly `tr b(G) G`. -/
theorem raisedPositiveCost_trace {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℂ))
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian)
    (hV : (V : Matrix (Fin n) (Fin n) ℂ).IsHermitian)
    (hsign : (V : Matrix (Fin n) (Fin n) ℂ) * G * V = -G) (θ : ℝ) :
    (cfc (raisedPositiveCost θ) G).trace.re = (cfc (raisedWeight θ) G * G).trace.re := by
  have href := re_trace_cfc_reflect V G hG hV hsign (raisedPositiveCost θ)
  rw [re_trace_cfc_eq_sum_eigen G hG, re_trace_cfc_eq_sum_eigen G hG] at href
  have hsum : (∑ i, raisedPositiveCost θ (hG.eigenvalues i)) +
      (∑ i, raisedPositiveCost θ (-hG.eigenvalues i)) =
      2 * ∑ i, raisedWeight θ (hG.eigenvalues i) * hG.eigenvalues i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [mul_assoc] using raisedPositiveCost_pair θ (hG.eigenvalues i)
  have hprod : cfc (fun x : ℝ => raisedWeight θ x * x) G = cfc (raisedWeight θ) G * G := by
    rw [cfc_mul (p := IsSelfAdjoint) (raisedWeight θ) (fun x : ℝ => x) G
      (continuousOn_matrix_spectrum G hG _) (by fun_prop), cfc_id' (p := IsSelfAdjoint) ℝ G hG]
  rw [← hprod, re_trace_cfc_eq_sum_eigen G hG, re_trace_cfc_eq_sum_eigen G hG]
  linarith

/-- The logarithmic trace inequality applies to the precise discontinuous cutoff weight. -/
theorem raised_log_trace_nonpos {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℂ))
    (G R : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian) (hR : R.PosDef)
    (hV : (V : Matrix (Fin n) (Fin n) ℂ).IsHermitian)
    (hsign : (V : Matrix (Fin n) (Fin n) ℂ) * G * V = -G)
    (hcong : (V : Matrix (Fin n) (Fin n) ℂ) * R * V = NormedSpace.exp G * R * NormedSpace.exp G)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (cfc (raisedWeight θ) G * (CFC.log R + G)).trace.re ≤ 0 := by
  exact log_trace_nonpos V G R hG hR hV hsign hcong (raisedWeight θ)
    (raisedWeight_monotone θ) (raisedWeight_neg hθ)

end
end Proof
