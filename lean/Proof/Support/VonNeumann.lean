/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

-- Adapted from local lean-schatten-norms; source pins and changes: origin.json.
public import Proof.Support.SingularSystem
public import Proof.Support.Substochastic

/-! # Von Neumann's trace inequality for rectangular maps -/

@[expose] public section
namespace MI02.Support
open scoped InnerProductSpace
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

noncomputable def overlapCoeff (A B : E →ₗ[𝕜] F)
    (i j : Fin (Module.finrank 𝕜 E)) : ℝ :=
  ‖inner 𝕜 (singularLeft A i) (singularLeft B j)‖ *
    ‖inner 𝕜 (singularRight A i) (singularRight B j)‖

theorem norm_singularLeft_le_one (T : E →ₗ[𝕜] F) (i : Fin (Module.finrank 𝕜 E)) :
    ‖singularLeft T i‖ ≤ 1 := by
  by_cases hi : T.singularValues i = 0
  · simp [singularLeft_eq_zero T i hi]
  · rw [norm_singularLeft T i hi]

theorem overlapCoeff_symm (A B : E →ₗ[𝕜] F) (i j : Fin (Module.finrank 𝕜 E)) :
    overlapCoeff A B i j = overlapCoeff B A j i := by
  simp only [overlapCoeff, norm_inner_symm (singularLeft A i) (singularLeft B j),
    norm_inner_symm (singularRight A i) (singularRight B j)]

theorem overlapCoeff_row_le_one (A B : E →ₗ[𝕜] F) (i : Fin (Module.finrank 𝕜 E)) :
    ∑ j, overlapCoeff A B i j ≤ 1 := by
  have hfirst : ∑ j, ‖inner 𝕜 (singularLeft A i) (singularLeft B j)‖ ^ 2 ≤ 1 := by
    simp_rw [norm_inner_symm (singularLeft A i)]
    have hb := singularLeft_bessel B (singularLeft A i)
    have hn := norm_singularLeft_le_one A i
    nlinarith [norm_nonneg (singularLeft A i)]
  have hsecond : ∑ j, ‖inner 𝕜 (singularRight A i) (singularRight B j)‖ ^ 2 = 1 := by
    rw [(singularRight B).sum_sq_norm_inner_left,
      (singularRight A).orthonormal.norm_eq_one i, one_pow]
  calc
    ∑ j, overlapCoeff A B i j ≤
        Real.sqrt (∑ j, ‖inner 𝕜 (singularLeft A i) (singularLeft B j)‖ ^ 2) *
        Real.sqrt (∑ j, ‖inner 𝕜 (singularRight A i) (singularRight B j)‖ ^ 2) := by
      exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ ≤ 1 := by
      rw [hsecond, Real.sqrt_one, mul_one]
      exact Real.sqrt_le_one.mpr hfirst

theorem overlapCoeff_col_le_one (A B : E →ₗ[𝕜] F) (j : Fin (Module.finrank 𝕜 E)) :
    ∑ i, overlapCoeff A B i j ≤ 1 := by
  simp_rw [overlapCoeff_symm A B]
  exact overlapCoeff_row_le_one B A j

theorem tracePairing_le_overlap (A B : E →ₗ[𝕜] F) :
    ‖tracePairing A B‖ ≤
      ∑ i : Fin (Module.finrank 𝕜 E), ∑ j : Fin (Module.finrank 𝕜 E),
        A.singularValues i * B.singularValues j * overlapCoeff A B i j := by
  unfold tracePairing
  rw [LinearMap.trace_eq_sum_inner _ (singularRight A)]
  simp_rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [singularSystem_reconstruct B (singularRight A i), apply_singularRight A i]
  simp only [sum_inner, inner_smul_left, inner_smul_right, Finset.mul_sum]
  apply (norm_sum_le _ _).trans_eq
  apply Finset.sum_congr rfl
  intro j _
  simp only [norm_mul, RCLike.norm_conj, RCLike.norm_ofReal,
    abs_of_nonneg (A.singularValues_nonneg i), abs_of_nonneg (B.singularValues_nonneg j)]
  rw [norm_inner_symm (singularRight B j) (singularRight A i),
    norm_inner_symm (singularLeft B j) (singularLeft A i)]
  dsimp [overlapCoeff]
  ring

theorem sum_singularValues_mul (A B : E →ₗ[𝕜] F) :
    (∑ i ∈ A.singularValues.support, A.singularValues i * B.singularValues i) =
      ∑ i : Fin (Module.finrank 𝕜 E), A.singularValues i * B.singularValues i := by
  rw [A.support_singularValues, Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ A.singularValues i * B.singularValues i) (Module.finrank 𝕜 E)]
  apply Finset.sum_subset (Finset.range_mono A.finrank_range_le)
  intro i _ hi
  rw [A.singularValues_eq_zero_iff_le_finrank_range.mpr
    (Nat.le_of_not_gt fun h ↦ hi (Finset.mem_range.mpr h)), zero_mul]

theorem vonNeumann_tracePairing (A B : E →ₗ[𝕜] F) :
    ‖tracePairing A B‖ ≤
      ∑ i ∈ A.singularValues.support, A.singularValues i * B.singularValues i := by
  rw [sum_singularValues_mul]
  apply (tracePairing_le_overlap A B).trans
  exact substochastic_rearrangement (overlapCoeff A B)
    (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (overlapCoeff_row_le_one A B) (overlapCoeff_col_le_one A B)
    (fun i ↦ A.singularValues i) (fun i ↦ B.singularValues i)
    (fun i ↦ A.singularValues_nonneg i) (fun i ↦ B.singularValues_nonneg i)
    (fun _ _ h ↦ A.singularValues_antitone h) (fun _ _ h ↦ B.singularValues_antitone h)

end MI02.Support
