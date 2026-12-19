/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Support.Defs

-- Adapted from local lean-schatten-norms; source pins and changes: origin.json.

@[expose] public section
namespace MI02.Support
open scoped InnerProductSpace
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

theorem norm_sq_apply_eq_sum (T : E →ₗ[𝕜] F) (x : E) :
    ‖T x‖ ^ 2 = ∑ i, T.isSymmetric_adjoint_comp_self.eigenvalues rfl i *
      ‖inner 𝕜 (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i) x‖ ^ 2 := by
  let hG := T.isSymmetric_adjoint_comp_self
  let b := hG.eigenvectorBasis rfl
  calc
    ‖T x‖ ^ 2 = RCLike.re (inner 𝕜 x ((T.adjoint.comp T) x)) := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
    _ = RCLike.re (∑ i, inner 𝕜 x (b i) * inner 𝕜 (b i) ((T.adjoint.comp T) x)) := by
      rw [b.sum_inner_mul_inner]
    _ = _ := by
      rw [map_sum]
      apply Fintype.sum_congr
      intro i
      rw [← hG (b i) x]
      rw [show (T.adjoint.comp T) (b i) = (hG.eigenvalues rfl i : 𝕜) • b i from
        hG.apply_eigenvectorBasis rfl i]
      rw [inner_smul_left, ← inner_conj_symm x (b i)]
      simp only [RCLike.conj_ofReal]
      rw [mul_left_comm, RCLike.conj_mul]
      simp [b, hG]

theorem operatorNorm_eq_singularValue_zero (A : E →ₗ[𝕜] F) :
    operatorNorm A = A.singularValues 0 := by
  by_cases hd : Module.finrank 𝕜 E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hA : A = 0 := Subsingleton.elim _ _
    simp [hA, operatorNorm]
  have hdim : 0 < Module.finrank 𝕜 E := Nat.pos_of_ne_zero hd
  let hG := A.isSymmetric_adjoint_comp_self
  let b := hG.eigenvectorBasis rfl
  let i₀ : Fin (Module.finrank 𝕜 E) := ⟨0, hdim⟩
  have hs : A.singularValues 0 = Real.sqrt (hG.eigenvalues rfl i₀) :=
    A.singularValues_of_lt rfl hdim
  apply le_antisymm
  · apply A.toContinuousLinearMap.opNorm_le_bound (A.singularValues_nonneg 0)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (A.singularValues_nonneg 0) (norm_nonneg x))).mp
    rw [mul_pow, A.sq_singularValues_of_lt rfl hdim]
    change ‖A x‖ ^ 2 ≤ _
    rw [norm_sq_apply_eq_sum]
    rw [← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact hG.eigenvalues_antitone rfl (show i₀ ≤ i from Nat.zero_le i)
  · have hn : ‖A (b i₀)‖ = A.singularValues 0 := by
      apply (sq_eq_sq₀ (norm_nonneg _) (A.singularValues_nonneg 0)).mp
      rw [A.sq_singularValues_of_lt rfl hdim]
      calc
        ‖A (b i₀)‖ ^ 2 = RCLike.re (inner 𝕜 (b i₀) ((A.adjoint.comp A) (b i₀))) := by
          rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
        _ = _ := by
          rw [show (A.adjoint.comp A) (b i₀) = (hG.eigenvalues rfl i₀ : 𝕜) • b i₀ from
            hG.apply_eigenvectorBasis rfl i₀]
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i₀]
          simp only [RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]
          rfl
    have hb : ‖b i₀‖ = 1 := b.orthonormal.norm_eq_one i₀
    have h := A.toContinuousLinearMap.le_opNorm (b i₀)
    simpa [operatorNorm, hn, hb] using h

theorem operatorNorm_adjoint (A : E →ₗ[𝕜] F) : operatorNorm A.adjoint = operatorNorm A := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  unfold operatorNorm
  rw [LinearMap.adjoint_toContinuousLinearMap]
  exact ContinuousLinearMap.adjoint.norm_map _

end MI02.Support
