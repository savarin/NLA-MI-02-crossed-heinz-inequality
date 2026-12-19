/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RaisedOverlap

/-! # The raised matrix trace comparison of MI-02, Lemma 4 -/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The full raised trace inequality in normalized spectral coordinates. -/
theorem raised_trace_le {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℂ))
    (T G R : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsHermitian) (hG : G.IsHermitian) (hR : R.PosDef)
    (hTspec : ∀ x ∈ spectrum ℝ T, x ∈ Ico (0 : ℝ) 1)
    (hnorm : ‖cfc rationalF T‖ < 1 / 2)
    (hV : (V : Matrix (Fin n) (Fin n) ℂ).IsHermitian)
    (hsign : (V : Matrix (Fin n) (Fin n) ℂ) * G * V = -G)
    (hcong : (V : Matrix (Fin n) (Fin n) ℂ) * R * V = NormedSpace.exp G * R * NormedSpace.exp G)
    (hlog : CFC.log R = -cfc omega T) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    (cfc phi (CFC.sqrt (cfc rationalF T) * raisedTanh G θ * CFC.sqrt (cfc rationalF T))).trace.re ≤
      (cfc phi (cfc rationalF T * cfc (fun x : ℝ => max x θ) T)).trace.re := by
  have hsmall : ‖cfc rationalF T‖ * ‖raisedTanh G θ‖ < 1 / 2 := by
    calc
      _ ≤ ‖cfc rationalF T‖ * 1 :=
        mul_le_mul_of_nonneg_left (raisedTanh_norm_lt_one G hθ).le (norm_nonneg _)
      _ < 1 / 2 := by rw [mul_one]; exact hnorm
  have hcomp := trace_cfc_sandwich_phi_le T G hT hG rationalF
    (fun g : ℝ => max |Real.tanh g| θ)
    (fun x hx => rationalF_nonneg (hTspec x hx).1)
    (fun g _ => (abs_nonneg (Real.tanh g)).trans (le_max_left _ _)) hsmall
  have hgap := raised_overlap_nonpos V T G R hT hG hR
    (fun i => hTspec _ (hT.eigenvalues_mem_spectrum_real i)) hV hsign hcong hlog hθ
  have htarget : (cfc phi (cfc rationalF T * cfc (fun x : ℝ => max x θ) T)).trace.re =
      ∑ i, phi (rationalF (hT.eigenvalues i) * max (hT.eigenvalues i) θ) := by
    let f : ℝ → ℝ := fun x => rationalF x * max x θ
    have hf := continuousOn_matrix_spectrum T hT f
    have hphi : ContinuousOn phi (f '' spectrum ℝ T) := by
      rw [hT.spectrum_real_eq_range_eigenvalues]
      exact ((Set.finite_range hT.eigenvalues).image f).continuousOn phi
    rw [← cfc_mul (p := IsSelfAdjoint) rationalF (fun x : ℝ => max x θ) T
      (continuousOn_matrix_spectrum T hT rationalF) (continuousOn_matrix_spectrum T hT _),
      ← cfc_comp' (p := IsSelfAdjoint) phi f T hphi hf hT,
      re_trace_cfc_eq_sum_eigen T hT]
  have heq : (∑ i, ∑ j, spectralOverlap T G hT hG i j *
      raisedGap θ |Real.tanh (hG.eigenvalues j)| (hT.eigenvalues i)) =
      (∑ i, ∑ j, spectralOverlap T G hT hG i j *
        phi (rationalF (hT.eigenvalues i) * max |Real.tanh (hG.eigenvalues j)| θ)) -
      ∑ i, phi (rationalF (hT.eigenvalues i) * max (hT.eigenvalues i) θ) := by
    simp only [raisedGap, mul_sub, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, spectralOverlap_row_sum T G hT hG, one_mul]
  rw [heq] at hgap
  rw [htarget]
  exact hcomp.trans (sub_nonpos.mp hgap)

/-- Specialization to the paper's `L`, `T`, and `R`, including singular PSD `D`. -/
theorem normal_raised_trace_le {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℂ))
    (D G : Matrix (Fin n) (Fin n) ℂ) (hD : D.PosSemidef) (hG : G.IsHermitian)
    (hV : (V : Matrix (Fin n) (Fin n) ℂ).IsHermitian)
    (hsign : (V : Matrix (Fin n) (Fin n) ℂ) * G * V = -G)
    (hcong : (V : Matrix (Fin n) (Fin n) ℂ) * (normalH D)⁻¹ * V =
      NormedSpace.exp G * (normalH D)⁻¹ * NormedSpace.exp G)
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    (cfc phi (normalL D * raisedTanh G θ * normalL D)).trace.re ≤
      (cfc phi (normalL D ^ 2 * cfc (fun x : ℝ => max x θ) (matrixF D))).trace.re := by
  have hf : cfc rationalF (matrixF D) = normalL D ^ 2 := by
    rw [cfc_rationalF _ (matrixF_posSemidef D hD), normalL_sq D hD]
  have hn : ‖cfc rationalF (matrixF D)‖ < 1 / 2 := by
    rw [hf]
    exact normalL_sq_norm_lt_half D hD
  have hh := raised_trace_le V (matrixF D) G (normalH D)⁻¹ (matrixF_posSemidef D hD).1 hG
    (normalH_posDef hD).inv (matrixF_spectrum_mem D hD) hn hV hsign hcong
    (log_normal_inverse_eq_neg_omega D hD) hθ
  have hs : CFC.sqrt (normalL D ^ 2) = normalL D := by
    rw [pow_two, CFC.sqrt_mul_self _ (show (0 : Matrix (Fin n) (Fin n) ℂ) ≤ normalL D from CFC.sqrt_nonneg _)]
  rw [hf, hs] at hh
  exact hh

end Proof
