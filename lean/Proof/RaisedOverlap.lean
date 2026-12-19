/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RaisedTrace
public import Proof.NormalizedLog
public import Proof.SpectralSeriesComparison

/-! # Closing the raised trace argument's finite overlap sum -/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The full overlap sum in the raised trace proof is nonpositive under the normalized sign identities. -/
theorem raised_overlap_nonpos {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℂ))
    (T G R : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsHermitian) (hG : G.IsHermitian) (hR : R.PosDef)
    (hx : ∀ i, hT.eigenvalues i ∈ Ico (0 : ℝ) 1)
    (hV : (V : Matrix (Fin n) (Fin n) ℂ).IsHermitian)
    (hsign : (V : Matrix (Fin n) (Fin n) ℂ) * G * V = -G)
    (hcong : (V : Matrix (Fin n) (Fin n) ℂ) * R * V = NormedSpace.exp G * R * NormedSpace.exp G)
    (hlog : CFC.log R = -cfc omega T) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    (∑ i, ∑ j, spectralOverlap T G hT hG i j *
      raisedGap θ |Real.tanh (hG.eigenvalues j)| (hT.eigenvalues i)) ≤ 0 := by
  let b := raisedWeight θ
  have hbound := raised_overlap_le hT.eigenvalues hG.eigenvalues
    (spectralOverlap T G hT hG) hθ hx
    (spectralOverlap_nonneg T G hT hG) (spectralOverlap_col_sum T G hT hG)
  have hcost : (∑ j, raisedPositiveCost θ (hG.eigenvalues j)) = (cfc b G * G).trace.re := by
    rw [← re_trace_cfc_eq_sum_eigen G hG]
    exact raisedPositiveCost_trace V G hG hV hsign θ
  have hlogs : (∑ j, b (hG.eigenvalues j) *
      (-(∑ i, spectralOverlap T G hT hG i j * omega (hT.eigenvalues i)))) =
      (cfc b G * CFC.log R).trace.re := by
    rw [hlog, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, Matrix.trace_mul_comm,
      trace_cfc_mul_eq_overlap T G hT hG omega b, Complex.ofReal_re]
    simp only [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold spectralOverlap
    ring
  have hnonpos := raised_log_trace_nonpos V G R hG hR hV hsign hcong hθ.1
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at hnonpos
  rw [Finset.sum_add_distrib, hcost, hlogs] at hbound
  exact hbound.trans hnonpos

end Proof
