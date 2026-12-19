/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LogDerivative
public import Proof.FiniteFunctionalCalculus
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The logarithmic trace inequality of MI-02, Lemma 2 -/

@[expose] public section

namespace Proof

open Matrix Set Filter MeasureTheory Topology
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Real trace after multiplication by a fixed matrix, as a continuous real linear functional. -/
noncomputable def weightedRealTrace {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.comp
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ) B))

/-- The concrete formula for the weighted trace functional. -/
theorem weightedRealTrace_apply {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℂ) :
    weightedRealTrace B A = (B * A).trace.re := by
  rfl

/-- The derivative of the weighted logarithmic trace is at least its `2 G` baseline. -/
theorem log_path_trace_hasDerivAt_lower {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) (hR : R.PosDef) (b : ℝ → ℝ) (hb : Monotone b) (s : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ => (cfc b G * CFC.log (logarithmicPath G R t)).trace.re) d s ∧
      2 * (cfc b G * G).trace.re ≤ d := by
  let P := logarithmicPath G R s
  let B := cfc b G
  let L := weightedRealTrace B
  let F := fun x : ℝ => (P + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
    (G * P + P * G) * (P + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
  let S := fun x : ℝ => resolventBaseline P x * G + G * resolventBaseline P x
  have hP : P.PosDef := logarithmicPath_posDef G R hG hR s
  have hF : IntegrableOn F (Ioi 0) := log_path_derivative_integrableOn G R hG hR s
  have hS : IntegrableOn S (Ioi 0) :=
    ((resolventBaseline_integrableOn P hP).mul_const G).add
      ((resolventBaseline_integrableOn P hP).const_mul G)
  have hmono : (∫ x : ℝ in Ioi 0, L (S x)) ≤ ∫ x : ℝ in Ioi 0, L (F x) := by
    apply integral_mono_ae (L.integrable_comp hS) (L.integrable_comp hF)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hsplit : F x = S x + x • matrixComm (P + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
        (matrixComm (P + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ G) :=
      logarithmic_resolvent_split P G hP x hx.le
    have hnonneg := logarithmic_resolvent_commutator_nonneg P G hP hG b hb x hx.le
    have he := congrArg L hsplit
    rw [map_add, map_smul] at he
    rw [he]
    change L (S x) ≤ L (S x) + x *
      (B * matrixComm (P + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
        (matrixComm (P + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ G)).trace.re
    linarith
  rw [L.integral_comp_comm hS, L.integral_comp_comm hF, integral_logarithmic_baseline P G hP,
    map_add] at hmono
  have hd := L.hasFDerivAt.comp_hasDerivAt s (matrix_log_path_hasDerivAt G R hG hR s)
  refine ⟨L (∫ x : ℝ in Ioi 0, F x), ?_, ?_⟩
  · exact hd
  · have hLG : L G = (cfc b G * G).trace.re := weightedRealTrace_apply B G
    rw [← hLG]
    linarith

/-- Integrating the derivative lower bound along the full positive path. -/
theorem log_trace_increment_lower {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) (hR : R.PosDef) (b : ℝ → ℝ) (hb : Monotone b) :
    2 * (cfc b G * G).trace.re ≤
      (cfc b G * (CFC.log (NormedSpace.exp G * R * NormedSpace.exp G) - CFC.log R)).trace.re := by
  let c := (cfc b G * G).trace.re
  let f := fun s : ℝ => (cfc b G * CFC.log (logarithmicPath G R s)).trace.re - (2 * c) * s
  have hf (s : ℝ) : ∃ d : ℝ, HasDerivAt f d s ∧ 0 ≤ d := by
    obtain ⟨d, hd, hle⟩ := log_path_trace_hasDerivAt_lower G R hG hR b hb s
    refine ⟨d - 2 * c, ?_, sub_nonneg.mpr hle⟩
    have hlin : HasDerivAt (fun t : ℝ => (2 * c) * t) (2 * c) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (2 * c)
    change HasDerivAt (fun t : ℝ => (cfc b G * CFC.log (logarithmicPath G R t)).trace.re -
      (2 * c) * t) (d - 2 * c) s
    simpa only [Pi.sub_def] using hd.sub hlin
  have hm : MonotoneOn f (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro s _
      exact (hf s).choose_spec.1.continuousAt.continuousWithinAt
    · intro s _
      exact (hf s).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hf s).choose_spec.1.deriv]
      exact (hf s).choose_spec.2
  have h := hm (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) zero_le_one
  dsimp only [f, logarithmicPath] at h
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, one_smul,
    mul_zero, mul_one, sub_zero] at h
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  dsimp only [c] at h
  linarith

/-- The paper's logarithmic trace inequality for every odd nondecreasing scalar function. -/
theorem log_trace_nonpos {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℂ))
    (G R : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian) (hR : R.PosDef)
    (hV : (V : Matrix (Fin n) (Fin n) ℂ).IsHermitian)
    (hsign : (V : Matrix (Fin n) (Fin n) ℂ) * G * V = -G)
    (hcong : (V : Matrix (Fin n) (Fin n) ℂ) * R * V = NormedSpace.exp G * R * NormedSpace.exp G)
    (b : ℝ → ℝ) (hb : Monotone b) (hodd : ∀ x, b (-x) = -b x) :
    (cfc b G * (CFC.log R + G)).trace.re ≤ 0 := by
  apply log_trace_nonpos_of_log_increment V G R hG hR hV hsign b hodd
  rw [hcong]
  exact log_trace_increment_lower G R hG hR b hb

end Proof
