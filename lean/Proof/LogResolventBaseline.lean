/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LogMatrixIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The baseline integral in the logarithmic trace derivative -/

@[expose] public section

namespace Proof

open Matrix Set Filter MeasureTheory Topology
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Antiderivative of the scalar baseline term. -/
theorem resolvent_baseline_antiderivative {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => -r / (r + t)) (r / (r + x) ^ 2) x := by
  have hh := (((hasDerivAt_id x).const_add r).inv (by linarith : r + x ≠ 0)).const_mul (-r)
  convert hh using 1
  · ext t
    simp only [div_eq_mul_inv, Pi.inv_apply, id_eq]
  · simp only [id_eq, one_mul, mul_neg, neg_mul, neg_neg, div_eq_mul_inv]

/-- The scalar baseline antiderivative vanishes at infinity. -/
theorem resolvent_baseline_tendsto (r : ℝ) :
    Tendsto (fun x : ℝ => -r / (r + x)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop r tendsto_id)

/-- The baseline term is absolutely integrable. -/
theorem resolvent_baseline_integrableOn {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => r / (r + x) ^ 2) (Ioi 0) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx => resolvent_baseline_antiderivative hr hx)
    (fun x _ => div_nonneg hr.le (sq_nonneg _)) (resolvent_baseline_tendsto r)

/-- Every positive scalar eigenvalue contributes exactly one to the baseline integral. -/
theorem integral_resolvent_baseline {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ in Ioi 0, r / (r + x) ^ 2) = 1 := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx => resolvent_baseline_antiderivative hr hx)
    (resolvent_baseline_integrableOn hr) (resolvent_baseline_tendsto r)
  simpa only [add_zero, neg_div, div_self hr.ne', neg_one_mul, zero_sub, neg_neg] using hh

/-- The matrix baseline `Q - x Q²`. -/
noncomputable def resolventBaseline {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let Q := (R + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
  Q - x • (Q * Q)

/-- Its scalar coordinates are `r/(r+x)^2`. -/
theorem resolventBaseline_eq_spectral {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.PosDef) (x : ℝ) (hx : 0 ≤ x) :
    resolventBaseline R x = realSpectralMap hR.1.eigenvectorUnitary
      (fun i => hR.1.eigenvalues i / (hR.1.eigenvalues i + x) ^ 2) := by
  let f : ℝ → ℝ := fun r => (r + x)⁻¹
  have hs : IsSelfAdjoint R := hR.1
  calc
    _ = cfc (fun r : ℝ => f r - x * (f r) ^ 2) R := by
      rw [cfc_sub (p := IsSelfAdjoint) f (fun r : ℝ => x * (f r) ^ 2) R
          (continuousOn_matrix_spectrum R hR.1 f)
          (continuousOn_matrix_spectrum R hR.1 _),
        cfc_const_mul x (fun r : ℝ => (f r) ^ 2) R
          (continuousOn_matrix_spectrum R hR.1 _), cfc_pow f 2 R
          (continuousOn_matrix_spectrum R hR.1 f), cfc_shifted_resolvent R hR x hx, pow_two]
      rfl
    _ = cfc (fun r : ℝ => r / (r + x) ^ 2) R := by
      apply cfc_congr
      intro r hr
      have hd : r + x ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (hR.isStrictlyPositive.spectrum_pos hr) hx)
      dsimp only [f]
      field_simp
      ring
    _ = _ := cfc_eq_realSpectralMap R hR.1 _

/-- The matrix baseline is absolutely integrable. -/
theorem resolventBaseline_integrableOn {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.PosDef) : IntegrableOn (resolventBaseline R) (Ioi 0) := by
  have hv : IntegrableOn (fun x : ℝ => fun i : Fin n =>
      hR.1.eigenvalues i / (hR.1.eigenvalues i + x) ^ 2) (Ioi 0) :=
    integrable_pi_iff.mpr (fun i => resolvent_baseline_integrableOn (hR.eigenvalues_pos i))
  apply ((realSpectralMap hR.1.eigenvectorUnitary).integrable_comp hv).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (resolventBaseline_eq_spectral R hR x hx.le).symm

/-- Integrating `Q - x Q²` gives the identity, with no commutativity assumption on other matrices. -/
theorem integral_resolventBaseline {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.PosDef) : (∫ x : ℝ in Ioi 0, resolventBaseline R x) = 1 := by
  have hv : IntegrableOn (fun x : ℝ => fun i : Fin n =>
      hR.1.eigenvalues i / (hR.1.eigenvalues i + x) ^ 2) (Ioi 0) :=
    integrable_pi_iff.mpr (fun i => resolvent_baseline_integrableOn (hR.eigenvalues_pos i))
  calc
    _ = ∫ x : ℝ in Ioi 0, realSpectralMap hR.1.eigenvectorUnitary
        (fun i => hR.1.eigenvalues i / (hR.1.eigenvalues i + x) ^ 2) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact resolventBaseline_eq_spectral R hR x hx.le
    _ = realSpectralMap hR.1.eigenvectorUnitary
        (∫ x : ℝ in Ioi 0, fun i => hR.1.eigenvalues i / (hR.1.eigenvalues i + x) ^ 2) :=
      (realSpectralMap hR.1.eigenvectorUnitary).integral_comp_comm hv
    _ = realSpectralMap hR.1.eigenvectorUnitary (fun _ => 1) := by
      congr 1
      ext i
      rw [eval_integral (integrable_pi_iff.mp hv) i, integral_resolvent_baseline (hR.eigenvalues_pos i)]
    _ = 1 := by
      rw [← cfc_eq_realSpectralMap R hR.1 (fun _ : ℝ => 1), cfc_const_one (p := IsSelfAdjoint) ℝ R hR.1]

/-- The two baseline terms in the derivative integrate to exactly `2 G`. -/
theorem integral_logarithmic_baseline {n : ℕ} (R G : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.PosDef) :
    (∫ x : ℝ in Ioi 0, (resolventBaseline R x * G + G * resolventBaseline R x)) =
      G + G := by
  have hi := resolventBaseline_integrableOn R hR
  rw [integral_add (hi.mul_const G) (hi.const_mul G),
    integral_mul_const_of_integrable hi, integral_const_mul_of_integrable hi,
    integral_resolventBaseline R hR, Matrix.one_mul, Matrix.mul_one]

end Proof
