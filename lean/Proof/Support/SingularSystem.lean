/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

-- Adapted from local lean-schatten-norms; source pins and changes: origin.json.
public import Proof.Support.Defs
public import Mathlib.Analysis.MeanInequalities

/-! # A finite singular system, with zero vectors at zero singular values -/

@[expose] public section
namespace MI02.Support
open scoped InnerProductSpace
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

noncomputable def singularRight (T : E →ₗ[𝕜] F) :
    OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

noncomputable def singularLeft (T : E →ₗ[𝕜] F) (i : Fin (Module.finrank 𝕜 E)) : F :=
  ((T.singularValues i)⁻¹ : 𝕜) • T (singularRight T i)

theorem gram_singularRight (T : E →ₗ[𝕜] F) (i : Fin (Module.finrank 𝕜 E)) :
    (T.adjoint.comp T) (singularRight T i) =
      ((T.singularValues i ^ 2 : ℝ) : 𝕜) • singularRight T i := by
  rw [T.sq_singularValues_fin rfl]
  exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i

theorem norm_apply_singularRight (T : E →ₗ[𝕜] F) (i : Fin (Module.finrank 𝕜 E)) :
    ‖T (singularRight T i)‖ = T.singularValues i := by
  apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp
  calc
    ‖T (singularRight T i)‖ ^ 2 =
        RCLike.re (inner 𝕜 (singularRight T i) ((T.adjoint.comp T) (singularRight T i))) := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
    _ = _ := by
      rw [gram_singularRight, inner_smul_right, inner_self_eq_norm_sq_to_K,
        (singularRight T).orthonormal.norm_eq_one i]
      simp

theorem singularLeft_eq_zero (T : E →ₗ[𝕜] F) (i : Fin (Module.finrank 𝕜 E))
    (hi : T.singularValues i = 0) : singularLeft T i = 0 := by
  simp [singularLeft, hi]

theorem norm_singularLeft (T : E →ₗ[𝕜] F) (i : Fin (Module.finrank 𝕜 E))
    (hi : T.singularValues i ≠ 0) : ‖singularLeft T i‖ = 1 := by
  rw [singularLeft, norm_smul, norm_inv, RCLike.norm_ofReal, norm_apply_singularRight,
    abs_of_nonneg (T.singularValues_nonneg i), inv_mul_cancel₀ hi]

theorem singularLeft_inner_eq_zero (T : E →ₗ[𝕜] F)
    {i j : Fin (Module.finrank 𝕜 E)} (hij : i ≠ j) :
    inner 𝕜 (singularLeft T i) (singularLeft T j) = 0 := by
  unfold singularLeft
  rw [inner_smul_left, inner_smul_right, ← LinearMap.adjoint_inner_right,
    show T.adjoint (T (singularRight T j)) =
      ((T.singularValues j ^ 2 : ℝ) : 𝕜) • singularRight T j from gram_singularRight T j,
    inner_smul_right, (singularRight T).orthonormal.inner_eq_zero hij]
  simp

theorem apply_singularRight (T : E →ₗ[𝕜] F) (i : Fin (Module.finrank 𝕜 E)) :
    T (singularRight T i) = (T.singularValues i : 𝕜) • singularLeft T i := by
  by_cases hi : T.singularValues i = 0
  · have h : T (singularRight T i) = 0 := by
      apply norm_eq_zero.mp
      rw [norm_apply_singularRight, hi]
    simp [hi, h]
  · simp [singularLeft, smul_smul, hi]

theorem singularSystem_reconstruct (T : E →ₗ[𝕜] F) (x : E) :
    T x = ∑ i : Fin (Module.finrank 𝕜 E),
      ((T.singularValues i : 𝕜) * inner 𝕜 (singularRight T i) x) •
      singularLeft T i := by
  conv_lhs => rw [← (singularRight T).sum_repr' x]
  rw [map_sum]
  apply Fintype.sum_congr
  intro i
  rw [map_smul, apply_singularRight, smul_smul, mul_comm]

theorem singularLeft_bessel (T : E →ₗ[𝕜] F) (y : F) :
    ∑ i, ‖inner 𝕜 (singularLeft T i) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  let I := {i : Fin (Module.finrank 𝕜 E) // T.singularValues i ≠ 0}
  have ho : Orthonormal 𝕜 (fun i : I ↦ singularLeft T i.val) := by
    constructor
    · intro i
      exact norm_singularLeft T i.val i.property
    · intro i j hij
      exact singularLeft_inner_eq_zero T (fun h ↦ hij (Subtype.ext h))
  have hb := ho.sum_inner_products_le y (s := Finset.univ)
  have hz : ∑ i, ‖inner 𝕜 (singularLeft T i) y‖ ^ 2 =
      ∑ i : I, ‖inner 𝕜 (singularLeft T i.val) y‖ ^ 2 := by
    rw [← Fintype.sum_subtype_add_sum_subtype
      (fun i : Fin (Module.finrank 𝕜 E) ↦ T.singularValues i ≠ 0)
      (fun i ↦ ‖inner 𝕜 (singularLeft T i) y‖ ^ 2)]
    have hzero : ∑ i : {i : Fin (Module.finrank 𝕜 E) // ¬T.singularValues i ≠ 0},
        ‖inner 𝕜 (singularLeft T i.val) y‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [singularLeft_eq_zero T i.val (not_not.mp i.property)]
    rw [hzero, add_zero]
  rw [hz]
  simpa using hb

end MI02.Support
