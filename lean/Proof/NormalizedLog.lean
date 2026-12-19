/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NormalizedSpectrum
public import Proof.LogTraceInequality

/-! # The logarithmic coordinate in the eigenbasis used for the raised trace inequality -/

@[expose] public section

namespace Proof

open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The logarithm of the scalar Cayley coordinate is negative `omega`. -/
theorem log_cayley_eq_neg_omega {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Real.log ((1 - x) / (1 + x)) = -omega x := by
  have hp : 1 + x ≠ 0 := by linarith [hx.1]
  have hm : 1 - x ≠ 0 := by linarith [hx.2]
  unfold omega
  rw [Real.log_div hm hp, Real.log_div hp hm]
  ring

/-- The normalized inverse is the Cayley coordinate applied spectrally to `T`. -/
theorem cfc_cayley_matrixF {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (hD : D.PosSemidef) :
    cfc (fun x : ℝ => (1 - x) / (1 + x)) (matrixF D) = (normalH D)⁻¹ := by
  let T := matrixF D
  have hHerm : T.IsHermitian := (matrixF_posSemidef D hD).isHermitian
  have hT : IsSelfAdjoint T := hHerm
  have hn (x : ℝ) (hx : x ∈ spectrum ℝ T) : 1 + x ≠ 0 := by
    have h := matrixF_spectrum_mem D hD x hx
    linarith [h.1]
  rw [cfc_map_div (p := IsSelfAdjoint) (fun x : ℝ => 1 - x) (fun x : ℝ => 1 + x) T hn,
    cfc_sub (p := IsSelfAdjoint) (fun _ : ℝ => 1) (fun x : ℝ => x) T,
    cfc_const_one (p := IsSelfAdjoint) ℝ T hT, cfc_id' (p := IsSelfAdjoint) ℝ T hT,
    cfc_const_add (p := IsSelfAdjoint) 1 (fun x : ℝ => x) T,
    cfc_id' (p := IsSelfAdjoint) ℝ T hT, map_one, ← Matrix.nonsing_inv_eq_ringInverse]
  exact (normal_inverse_cayley D hD).symm

/-- The precise logarithmic coordinate identity used in the two-eigenbasis raised trace sum. -/
theorem log_normal_inverse_eq_neg_omega {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosSemidef) :
    CFC.log (normalH D)⁻¹ = -cfc omega (matrixF D) := by
  let T := matrixF D
  let f : ℝ → ℝ := fun x => (1 - x) / (1 + x)
  have hHerm : T.IsHermitian := (matrixF_posSemidef D hD).isHermitian
  have hT : IsSelfAdjoint T := hHerm
  have hf : ContinuousOn f (spectrum ℝ T) :=
    continuousOn_matrix_spectrum T hT f
  have hlog : ContinuousOn Real.log (f '' spectrum ℝ T) := by
    rw [hHerm.spectrum_real_eq_range_eigenvalues]
    exact ((Set.finite_range hHerm.eigenvalues).image f).continuousOn Real.log
  rw [CFC.log, ← cfc_cayley_matrixF D hD,
    ← cfc_comp' (p := IsSelfAdjoint) Real.log f T hlog hf hT]
  calc
    _ = cfc (fun x : ℝ => -omega x) T := by
      apply cfc_congr
      intro x hx
      exact log_cayley_eq_neg_omega (matrixF_spectrum_mem D hD x hx)
    _ = _ := cfc_neg omega T

end Proof
