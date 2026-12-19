/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Support.KyFanProduct
public import Proof.Support.SingularBases

/-! # Variational Ky Fan bounds and the triangle inequality for square linear maps -/

@[expose] public section

namespace MI02.Support

open Finset
open scoped InnerProductSpace BigOperators

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The trace pairing is additive in its first argument. -/
theorem tracePairing_add_left {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] (A B U : E →ₗ[𝕜] F) :
    tracePairing (A + B) U = tracePairing A U + tracePairing B U := by
  unfold tracePairing
  rw [LinearMap.comp_add, map_add]

/-- Any two orthonormal `k`-frames test at most the first `k` singular values. -/
theorem trace_isometry_le_sum (T : E →ₗ[𝕜] E) (k : ℕ)
    (U V : EuclideanSpace 𝕜 (Fin k) →ₗᵢ[𝕜] E) :
    ‖tracePairing (T.comp V.toLinearMap) U.toLinearMap‖ ≤
      ∑ i ∈ range k, T.singularValues i := by
  let X := T.comp V.toLinearMap
  have h := vonNeumann_tracePairing X U.toLinearMap
  rw [sum_singularValues_mul,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => X.singularValues i * U.toLinearMap.singularValues i)
      (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin k))), finrank_euclideanSpace_fin] at h
  apply h.trans
  apply sum_le_sum
  intro i hi
  have hU : U.toLinearMap.singularValues i ≤ 1 := by
    calc
      U.toLinearMap.singularValues i ≤ U.toLinearMap.singularValues 0 :=
        U.toLinearMap.singularValues_antitone (Nat.zero_le i)
      _ = operatorNorm U.toLinearMap := (operatorNorm_eq_singularValue_zero _).symm
      _ ≤ 1 := operatorNorm_isometry_le_one U
  have hX := singularValues_comp_isometry_le T V i
  have hm := mul_le_mul hX hU (U.toLinearMap.singularValues_nonneg i)
    (T.singularValues_nonneg i)
  simpa only [mul_one] using hm

/-- The first `k` singular values are attained by two orthonormal frames, including zero values. -/
theorem exists_trace_isometry_eq_sum (T : E →ₗ[𝕜] E) (k : ℕ)
    (hk : k ≤ Module.finrank 𝕜 E) :
    ∃ U V : EuclideanSpace 𝕜 (Fin k) →ₗᵢ[𝕜] E,
      tracePairing (T.comp V.toLinearMap) U.toLinearMap =
        ((∑ i ∈ range k, T.singularValues i : ℝ) : 𝕜) := by
  classical
  obtain ⟨b, hb⟩ := exists_singularLeft_basis T
  let J : Fin k → Fin (Module.finrank 𝕜 E) := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  have hJ : Function.Injective J := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : Fin (Module.finrank 𝕜 E) => z.val) h
  let u : Fin k → E := b ∘ J
  let v : Fin k → E := singularRight T ∘ J
  have hu : Orthonormal 𝕜 u := b.orthonormal.comp J hJ
  have hv : Orthonormal 𝕜 v := (singularRight T).orthonormal.comp J hJ
  let U := familyIsometry u hu
  let V := familyIsometry v hv
  refine ⟨U, V, ?_⟩
  unfold tracePairing
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin k) 𝕜),
    ← Fin.sum_univ_eq_sum_range, RCLike.ofReal_sum]
  apply Fintype.sum_congr
  intro i
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  change inner 𝕜 (U (EuclideanSpace.basisFun (Fin k) 𝕜 i))
    (T (V (EuclideanSpace.basisFun (Fin k) 𝕜 i))) = _
  rw [familyIsometry_apply, familyIsometry_apply]
  change inner 𝕜 (b (J i)) (T (singularRight T (J i))) = _
  rw [hb, inner_smul_right, b.inner_eq_one, mul_one]

/-- Triangle inequality for a Ky Fan sum of length at most the dimension. -/
theorem sum_singularValues_add_le_of_le_dim (A B : E →ₗ[𝕜] E) (k : ℕ)
    (hk : k ≤ Module.finrank 𝕜 E) :
    (∑ i ∈ range k, (A + B).singularValues i) ≤
      (∑ i ∈ range k, A.singularValues i) + ∑ i ∈ range k, B.singularValues i := by
  obtain ⟨U, V, hUV⟩ := exists_trace_isometry_eq_sum (A + B) k hk
  have hnorm : ‖tracePairing ((A + B).comp V.toLinearMap) U.toLinearMap‖ =
      ∑ i ∈ range k, (A + B).singularValues i := by
    rw [hUV, RCLike.norm_ofReal, abs_of_nonneg
      (sum_nonneg fun i _ => (A + B).singularValues_nonneg i)]
  calc
    (∑ i ∈ range k, (A + B).singularValues i) =
      ‖tracePairing ((A + B).comp V.toLinearMap) U.toLinearMap‖ := hnorm.symm
    _ = ‖tracePairing (A.comp V.toLinearMap) U.toLinearMap +
      tracePairing (B.comp V.toLinearMap) U.toLinearMap‖ := by
        rw [LinearMap.add_comp, tracePairing_add_left]
    _ ≤ ‖tracePairing (A.comp V.toLinearMap) U.toLinearMap‖ +
      ‖tracePairing (B.comp V.toLinearMap) U.toLinearMap‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (trace_isometry_le_sum A k U V) (trace_isometry_le_sum B k U V)

/-- Sums past the dimension contain only zero padding. -/
theorem sum_singularValues_eq_dim_of_ge (T : E →ₗ[𝕜] E) {k : ℕ}
    (hk : Module.finrank 𝕜 E ≤ k) :
    (∑ i ∈ range k, T.singularValues i) =
      ∑ i ∈ range (Module.finrank 𝕜 E), T.singularValues i := by
  symm
  apply sum_subset (range_mono hk)
  intro i hi hin
  exact T.singularValues_of_finrank_le (Nat.le_of_not_lt (fun h => hin (mem_range.mpr h)))

/-- Triangle inequality for every zero-padded Ky Fan sum. -/
theorem sum_singularValues_add_le (A B : E →ₗ[𝕜] E) (k : ℕ) :
    (∑ i ∈ range k, (A + B).singularValues i) ≤
      (∑ i ∈ range k, A.singularValues i) + ∑ i ∈ range k, B.singularValues i := by
  by_cases hk : k ≤ Module.finrank 𝕜 E
  · exact sum_singularValues_add_le_of_le_dim A B k hk
  · have hk' : Module.finrank 𝕜 E ≤ k := le_of_lt (lt_of_not_ge hk)
    rw [sum_singularValues_eq_dim_of_ge (A + B) hk',
      sum_singularValues_eq_dim_of_ge A hk', sum_singularValues_eq_dim_of_ge B hk']
    exact sum_singularValues_add_le_of_le_dim A B _ le_rfl

/-- A scalar factors out of a trace pairing in its first argument. -/
theorem tracePairing_smul_left {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] (c : 𝕜) (A U : E →ₗ[𝕜] F) :
    tracePairing (c • A) U = c * tracePairing A U := by
  unfold tracePairing
  rw [LinearMap.comp_smul, map_smul]
  rfl

/-- One-sided absolute homogeneity of a Ky Fan sum through the variational formula. -/
theorem sum_singularValues_smul_le_of_le_dim (c : 𝕜) (T : E →ₗ[𝕜] E) (k : ℕ)
    (hk : k ≤ Module.finrank 𝕜 E) :
    (∑ i ∈ range k, (c • T).singularValues i) ≤
      ‖c‖ * ∑ i ∈ range k, T.singularValues i := by
  obtain ⟨U, V, hUV⟩ := exists_trace_isometry_eq_sum (c • T) k hk
  have hnorm : ‖tracePairing ((c • T).comp V.toLinearMap) U.toLinearMap‖ =
      ∑ i ∈ range k, (c • T).singularValues i := by
    rw [hUV, RCLike.norm_ofReal, abs_of_nonneg
      (sum_nonneg fun i _ => (c • T).singularValues_nonneg i)]
  calc
    (∑ i ∈ range k, (c • T).singularValues i) =
      ‖tracePairing ((c • T).comp V.toLinearMap) U.toLinearMap‖ := hnorm.symm
    _ = ‖c‖ * ‖tracePairing (T.comp V.toLinearMap) U.toLinearMap‖ := by
      rw [LinearMap.smul_comp, tracePairing_smul_left, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (trace_isometry_le_sum T k U V) (norm_nonneg c)

/-- One-sided absolute homogeneity, allowing zero padding past the dimension. -/
theorem sum_singularValues_smul_le (c : 𝕜) (T : E →ₗ[𝕜] E) (k : ℕ) :
    (∑ i ∈ range k, (c • T).singularValues i) ≤
      ‖c‖ * ∑ i ∈ range k, T.singularValues i := by
  by_cases hk : k ≤ Module.finrank 𝕜 E
  · exact sum_singularValues_smul_le_of_le_dim c T k hk
  · have hk' : Module.finrank 𝕜 E ≤ k := le_of_lt (lt_of_not_ge hk)
    rw [sum_singularValues_eq_dim_of_ge (c • T) hk', sum_singularValues_eq_dim_of_ge T hk']
    exact sum_singularValues_smul_le_of_le_dim c T _ le_rfl

/-- Absolute homogeneity of every Ky Fan sum. -/
theorem sum_singularValues_smul (c : 𝕜) (T : E →ₗ[𝕜] E) (k : ℕ) :
    (∑ i ∈ range k, (c • T).singularValues i) =
      ‖c‖ * ∑ i ∈ range k, T.singularValues i := by
  apply le_antisymm (sum_singularValues_smul_le c T k)
  by_cases hc : c = 0
  · simp [hc]
  · have h := sum_singularValues_smul_le c⁻¹ (c • T) k
    rw [inv_smul_smul₀ hc, norm_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h (norm_nonneg c)
    have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    simpa only [← mul_assoc, mul_inv_cancel₀ hcn, one_mul] using hmul

end MI02.Support
