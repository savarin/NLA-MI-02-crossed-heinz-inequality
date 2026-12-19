/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LogMatrixIntegral
public import Proof.PositiveSingularValues
public import Proof.Support.KyFanVariational
public import Proof.Support.SpectralOrder

/-!
# Linear functionals of spectral integrals

Paper lines 135–142 integrate rational matrix functions against a scalar measure.
For a Hermitian matrix each spectral function is a finite sum `∑ g(λⱼ) Eⱼ`, so every real linear
functional of `cfc g X` is a finite sum of scalar integrals. A Ky Fan sum is attained by a real
linear functional that is bounded by the Ky Fan sum everywhere; this replaces matrix-valued
integration in the triangle inequality for each Ky Fan norm.
-/

@[expose] public section

namespace Proof

open Matrix Set Finset MeasureTheory
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : ℕ}

/-- The rank-one spectral projections of a Hermitian matrix. -/
noncomputable def spectralProjection (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian)
    (j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  realSpectralMap hX.eigenvectorUnitary (Pi.single j 1)

/-- Every spectral function is a finite real combination of the spectral projections. -/
theorem cfc_eq_sum_spectralProjection (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian)
    (g : ℝ → ℝ) : cfc g X = ∑ j, g (hX.eigenvalues j) • spectralProjection X hX j := by
  have hvec : (fun i => g (hX.eigenvalues i)) =
      ∑ j, g (hX.eigenvalues j) • (Pi.single j 1 : Fin n → ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [cfc_eq_realSpectralMap X hX g, hvec, map_sum]
  simp only [map_smul, spectralProjection]

/-- A real linear functional of a spectral function is a finite spectral sum. -/
theorem linear_cfc_eq_sum (ℓ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.IsHermitian) (g : ℝ → ℝ) :
    ℓ (cfc g X) = ∑ j, g (hX.eigenvalues j) * ℓ (spectralProjection X hX j) := by
  rw [cfc_eq_sum_spectralProjection X hX g, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Integrating a linear functional of a spectral family is the functional of the integral. -/
theorem integral_linear_cfc (ℓ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) (μ : Measure ℝ) (s : Set ℝ)
    (g : ℝ → ℝ → ℝ) (hint : ∀ j, IntegrableOn (fun t => g t (hX.eigenvalues j)) s μ) :
    IntegrableOn (fun t => ℓ (cfc (g t) X)) s μ ∧
      ∫ t in s, ℓ (cfc (g t) X) ∂μ = ℓ (cfc (fun x => ∫ t in s, g t x ∂μ) X) := by
  simp only [linear_cfc_eq_sum ℓ X hX]
  refine ⟨?_, ?_⟩
  · exact integrable_finsetSum _ (fun j _ => (hint j).mul_const _)
  · rw [integral_finsetSum _ (fun j _ => (hint j).mul_const _)]
    simp only [integral_mul_const]

/-- A Ky Fan sum is attained by a real linear functional bounded by it everywhere. -/
theorem exists_kyFan_functional (X : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : k ≤ n) :
    ∃ ℓ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ, ℓ X = kyFan X k ∧ ∀ M, ℓ M ≤ kyFan M k := by
  have hk' : k ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rwa [finrank_euclideanSpace_fin]
  obtain ⟨U, V, hUV⟩ := MI02.Support.exists_trace_isometry_eq_sum (Matrix.toEuclideanLin X) k hk'
  let ℓ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (MI02.Support.tracePairing
        ((Matrix.toEuclideanLin M).comp V.toLinearMap) U.toLinearMap).re
      map_add' := fun M N => by
        simp only [map_add, LinearMap.add_comp, MI02.Support.tracePairing_add_left,
          Complex.add_re]
      map_smul' := fun c M => by
        have h : Matrix.toEuclideanLin (c • M) = (c : ℂ) • Matrix.toEuclideanLin M := by
          rw [← map_smul]
          rfl
        simp only [h, LinearMap.smul_comp, MI02.Support.tracePairing_smul_left,
          Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
  refine ⟨ℓ, ?_, ?_⟩
  · change (MI02.Support.tracePairing ((Matrix.toEuclideanLin X).comp V.toLinearMap)
      U.toLinearMap).re = kyFan X k
    rw [hUV]
    exact Complex.ofReal_re _
  · intro M
    exact (Complex.re_le_norm _).trans
      (MI02.Support.trace_isometry_le_sum (Matrix.toEuclideanLin M) k U V)

/-- The real quadratic form of a matrix at a vector, a real linear functional. -/
noncomputable def quadraticForm (x : EuclideanSpace ℂ (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ where
  toFun M := RCLike.re (inner ℂ x (Matrix.toEuclideanLin M x))
  map_add' M N := by
    simp only [map_add, LinearMap.add_apply, inner_add_right]
  map_smul' c M := by
    have h : Matrix.toEuclideanLin (c • M) = (c : ℂ) • Matrix.toEuclideanLin M := by
      rw [← map_smul]
      rfl
    simp only [h, LinearMap.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]
    exact Complex.re_ofReal_mul c _

theorem quadraticForm_nonneg {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℂ (Fin n)) : 0 ≤ quadraticForm x M :=
  (Matrix.isPositive_toEuclideanLin_iff.mpr hM).re_inner_nonneg_right x

theorem quadraticForm_mono {M N : Matrix (Fin n) (Fin n) ℂ} (hMN : M ≤ N)
    (x : EuclideanSpace ℂ (Fin n)) : quadraticForm x M ≤ quadraticForm x N := by
  have h := quadraticForm_nonneg (sub_nonneg.mpr hMN).posSemidef x
  rw [map_sub] at h
  linarith

/-- Quadratic forms compare the decreasing eigenvalues. -/
theorem eigDesc_mono_of_quadraticForm {M N : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (hN : N.IsHermitian) (hMN : ∀ x, quadraticForm x M ≤ quadraticForm x N) (i : ℕ) :
    eigDesc hM i ≤ eigDesc hN i := by
  by_cases hi : i < n
  · have hi' : i < Fintype.card (Fin n) := by simpa using hi
    rw [eigDesc_of_lt hM hi', eigDesc_of_lt hN hi']
    unfold Matrix.IsHermitian.eigenvalues₀
    rw [isSymmetric_eigenvalues_cast (isSymmetric_toEuclideanLin_iff.mpr hM),
      isSymmetric_eigenvalues_cast (isSymmetric_toEuclideanLin_iff.mpr hN)]
    apply MI02.Support.eigenvalues_mono_of_quadratic_le
    exact hMN
  · rw [eigDesc_of_le hM (not_lt.mp hi), eigDesc_of_le hN (not_lt.mp hi)]

/-- Quadratic forms compare the singular values of PSD matrices. -/
theorem singularValues_mono_of_quadraticForm {M N : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hMN : ∀ x, quadraticForm x M ≤ quadraticForm x N)
    (i : ℕ) : singularValues M i ≤ singularValues N i := by
  rw [singularValues_eq_eigDesc hM, singularValues_eq_eigDesc hN]
  exact eigDesc_mono_of_quadraticForm hM.1 hN.1 hMN i

end Proof
