/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

-- Adapted from local lean-schatten-norms; source pins and changes: origin.json.
public import Proof.Support.IsometryFamilies
public import Proof.Support.VonNeumann

/-! # Partial-sum singular-value dominance for a rectangular product -/

@[expose] public section
namespace MI02.Support
open scoped InnerProductSpace
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

theorem sum_singularValues_comp_le_of_le_rank (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F)
    (k : ℕ) (hk : k ≤ Module.finrank 𝕜 (A.comp B).range) :
    (∑ i ∈ Finset.range k, (A.comp B).singularValues i) ≤
      ∑ i ∈ Finset.range k, A.singularValues i * B.singularValues i := by
  classical
  let T := A.comp B
  let J : Fin k → Fin (Module.finrank 𝕜 E) := fun i ↦
    ⟨i.val, lt_of_lt_of_le i.isLt (hk.trans T.finrank_range_le)⟩
  have hJ : Function.Injective J := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : Fin (Module.finrank 𝕜 E) ↦ z.val) h
  let u : Fin k → G := fun i ↦ singularLeft T (J i)
  let v : Fin k → E := fun i ↦ singularRight T (J i)
  have hσ (i : Fin k) : T.singularValues (J i) ≠ 0 :=
    (T.singularValues_pos_iff_lt_finrank_range.mpr (lt_of_lt_of_le i.isLt hk)).ne'
  have hu : Orthonormal 𝕜 u := by
    constructor
    · intro i
      exact norm_singularLeft T (J i) (hσ i)
    · intro i j hij
      exact singularLeft_inner_eq_zero T (fun h ↦ hij (hJ h))
  have hv : Orthonormal 𝕜 v := by
    simpa only [v, Function.comp_def] using (singularRight T).orthonormal.comp J hJ
  let U := familyIsometry u hu
  let V := familyIsometry v hv
  let X := B.comp V.toLinearMap
  let Y := A.adjoint.comp U.toLinearMap
  have htrace : tracePairing X Y = ((∑ i : Fin k, T.singularValues i : ℝ) : 𝕜) := by
    unfold tracePairing
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin k) 𝕜), RCLike.ofReal_sum]
    apply Fintype.sum_congr
    intro i
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    change inner 𝕜 (A.adjoint (U (EuclideanSpace.basisFun (Fin k) 𝕜 i)))
      (B (V (EuclideanSpace.basisFun (Fin k) 𝕜 i))) = _
    rw [A.adjoint_inner_left, familyIsometry_apply, familyIsometry_apply]
    change inner 𝕜 (singularLeft T (J i)) (T (singularRight T (J i))) = _
    rw [apply_singularRight, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_singularLeft T (J i) (hσ i)]
    simp [J]
  have hnorm : ‖tracePairing X Y‖ = ∑ i : Fin k, T.singularValues i := by
    rw [htrace, RCLike.norm_ofReal, abs_of_nonneg
      (Finset.sum_nonneg fun (i : Fin k) _ ↦ T.singularValues_nonneg i)]
  have hX (i : ℕ) : X.singularValues i ≤ B.singularValues i :=
    singularValues_comp_isometry_le B V i
  have hY (i : ℕ) : Y.singularValues i ≤ A.singularValues i := by
    apply (singularValues_comp_isometry_le A.adjoint U i).trans_eq
    rw [singularValues_adjoint]
  have h := vonNeumann_tracePairing X Y
  rw [sum_singularValues_mul, hnorm] at h
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ T.singularValues i) k,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ X.singularValues i * Y.singularValues i)
      (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin k))), finrank_euclideanSpace_fin] at h
  apply h.trans
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_comm] using mul_le_mul (hX i) (hY i) (Y.singularValues_nonneg i)
    (B.singularValues_nonneg i)

theorem sum_singularValues_comp_le (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) (k : ℕ) :
    (∑ i ∈ Finset.range k, (A.comp B).singularValues i) ≤
      ∑ i ∈ Finset.range k, A.singularValues i * B.singularValues i := by
  by_cases hk : k ≤ Module.finrank 𝕜 (A.comp B).range
  · exact sum_singularValues_comp_le_of_le_rank A B k hk
  let r := Module.finrank 𝕜 (A.comp B).range
  have hrk : r ≤ k := le_of_lt (lt_of_not_ge hk)
  have hs : (∑ i ∈ Finset.range k, (A.comp B).singularValues i) =
      ∑ i ∈ Finset.range r, (A.comp B).singularValues i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hrk)
    intro i _ hi
    exact (A.comp B).singularValues_eq_zero_iff_le_finrank_range.mpr
      (Nat.le_of_not_gt fun h ↦ hi (Finset.mem_range.mpr h))
  rw [hs]
  apply (sum_singularValues_comp_le_of_le_rank A B r le_rfl).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrk)
  intro i _ _
  exact mul_nonneg (A.singularValues_nonneg i) (B.singularValues_nonneg i)

end MI02.Support
