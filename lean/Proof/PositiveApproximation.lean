/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MatrixFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # Positive regularization and continuity of matrix powers at singular inputs -/

@[expose] public section

namespace Proof

open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adding a positive multiple of the identity makes a positive semidefinite matrix definite. -/
theorem posDef_add_pos_identity (D : Matrix ι ι ℂ) (hD : D.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (D + t • (1 : Matrix ι ι ℂ)).PosDef :=
  Matrix.PosDef.posSemidef_add hD (Matrix.PosDef.one.smul ht)

/-- Positive spectral powers are continuous on the whole positive cone, including its boundary. -/
theorem continuousOn_matrix_rpow (p : ℝ) (hp : 0 < p) :
    ContinuousOn (fun D : Matrix ι ι ℂ => CFC.rpow D p) {D | 0 ≤ D} := by
  have h := CFC.continuousOn_nnrpow (A := Matrix ι ι ℂ) (⟨p, hp.le⟩ : NNReal)
  convert h using 1
  funext D
  exact (CFC.nnrpow_eq_rpow (a := D) (show (0 : NNReal) < ⟨p, hp.le⟩ from hp)).symm

/-- Positive regularizations converge to the original matrix inside the positive cone. -/
theorem tendsto_positive_regularization (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    Tendsto (fun t : ℝ => D + t • (1 : Matrix ι ι ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝[{A : Matrix ι ι ℂ | 0 ≤ A}] D) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun t : ℝ => D + t • (1 : Matrix ι ι ℂ)) := by fun_prop
    have h := (hc.tendsto (0 : ℝ)).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [zero_smul, add_zero] using h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (posDef_add_pos_identity D hD ht).posSemidef.nonneg

/-- Real trace is continuous in finite dimensions. -/
theorem continuous_re_trace : Continuous (fun M : Matrix ι ι ℂ => M.trace.re) := by
  unfold Matrix.trace Matrix.diag
  fun_prop

end Proof
