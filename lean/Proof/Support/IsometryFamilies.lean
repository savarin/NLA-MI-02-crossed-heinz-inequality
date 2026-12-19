/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

-- Adapted from local lean-schatten-norms; source pins and changes: origin.json.
public import Proof.Support.SpectralOrder
public import Proof.Support.SingularAdjoint
public import Proof.Support.OperatorNorm

/-! # Finite orthonormal families and singular-value compression bounds -/

@[expose] public section
namespace MI02.Support
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

noncomputable def familyIsometry {ι : Type*} [Fintype ι] (v : ι → E) (hv : Orthonormal 𝕜 v) :
    EuclideanSpace 𝕜 ι →ₗᵢ[𝕜] E := by
  classical
  let b := EuclideanSpace.basisFun ι 𝕜
  let L : EuclideanSpace 𝕜 ι →ₗ[𝕜] E := b.toBasis.constr 𝕜 v
  have hb : Orthonormal 𝕜 (b.toBasis : ι → EuclideanSpace 𝕜 ι) := by
    simpa only [OrthonormalBasis.coe_toBasis] using b.orthonormal
  have hfun : L ∘ b.toBasis = v := by
    funext i
    exact b.toBasis.constr_basis 𝕜 v i
  have hL : Orthonormal 𝕜 (L ∘ b.toBasis) := hfun ▸ hv
  exact L.isometryOfOrthonormal (v := b.toBasis) hb hL

theorem familyIsometry_apply {ι : Type*} [Fintype ι] (v : ι → E) (hv : Orthonormal 𝕜 v) (i : ι) :
    familyIsometry v hv (EuclideanSpace.basisFun ι 𝕜 i) = v i := by
  classical
  change ((EuclideanSpace.basisFun ι 𝕜).toBasis.constr 𝕜 v) (EuclideanSpace.basisFun ι 𝕜 i) = v i
  exact (EuclideanSpace.basisFun ι 𝕜).toBasis.constr_basis 𝕜 v i

theorem singularValues_mono_of_norm_le (S : E →ₗ[𝕜] F) (T : E →ₗ[𝕜] G)
    (hST : ∀ x, ‖S x‖ ≤ ‖T x‖) (i : ℕ) : S.singularValues i ≤ T.singularValues i := by
  by_cases hi : i < Module.finrank 𝕜 E
  · rw [S.singularValues_of_lt rfl hi, T.singularValues_of_lt rfl hi]
    apply Real.sqrt_le_sqrt
    apply eigenvalues_mono_of_quadratic_le
    intro x
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hST x)
  · rw [S.singularValues_of_finrank_le (Nat.le_of_not_gt hi),
      T.singularValues_of_finrank_le (Nat.le_of_not_gt hi)]

theorem operatorNorm_isometry_le_one (U : E →ₗᵢ[𝕜] F) : operatorNorm U.toLinearMap ≤ 1 := by
  apply U.toLinearMap.toContinuousLinearMap.opNorm_le_bound zero_le_one
  intro x
  change ‖U x‖ ≤ 1 * ‖x‖
  rw [U.norm_map, one_mul]

theorem isometry_adjoint_norm_le (U : E →ₗᵢ[𝕜] F) (y : F) : ‖U.toLinearMap.adjoint y‖ ≤ ‖y‖ := by
  have h := operatorNorm_isometry_le_one U
  rw [← operatorNorm_adjoint U.toLinearMap] at h
  apply (U.toLinearMap.adjoint.toContinuousLinearMap.le_opNorm y).trans
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg y)).trans_eq (one_mul _)

theorem singularValues_isometry_adjoint_comp_le (A : E →ₗ[𝕜] F) (U : G →ₗᵢ[𝕜] F) (i : ℕ) :
    (U.toLinearMap.adjoint.comp A).singularValues i ≤ A.singularValues i :=
  singularValues_mono_of_norm_le _ _ (fun x ↦ isometry_adjoint_norm_le U (A x)) i

theorem singularValues_comp_isometry_le (A : E →ₗ[𝕜] F) (V : G →ₗᵢ[𝕜] E) (i : ℕ) :
    (A.comp V.toLinearMap).singularValues i ≤ A.singularValues i := by
  calc
    _ = (A.comp V.toLinearMap).adjoint.singularValues i := by rw [singularValues_adjoint]
    _ ≤ A.adjoint.singularValues i := by
      rw [LinearMap.adjoint_comp]
      exact singularValues_isometry_adjoint_comp_le A.adjoint V i
    _ = _ := by rw [singularValues_adjoint]

end MI02.Support
