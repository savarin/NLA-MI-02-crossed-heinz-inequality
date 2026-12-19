/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SignedDomination

/-!
# Rectangular polar support and Gram singular values

Paper lines 158–164. A rectangular `U` with `D = U U*` factors as `U = sqrt(D) V`, where
`V = g(D) U` and `g(x) = 1/sqrt(x)` on the positive spectrum and zero at zero. The factor `V`
is a contraction, but it need not be unitary or even square. Compressing by a contraction
lowers every singular value. The Gram matrices `R R*` and `R* R` have the same singular values,
namely the squared singular values of `R`, padded by zero.
-/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder

variable {m : ℕ}

/-- `R* R` has the squared singular values of `R`. -/
theorem singularValues_conjTranspose_mul_self {p q : ℕ} (R : Matrix (Fin p) (Fin q) ℂ)
    (i : ℕ) : singularValues (Rᴴ * R) i = (Matrix.toEuclideanLin R).singularValues i ^ 2 := by
  by_cases hi : i < q
  · rw [singularValues_eq_eigDesc (posSemidef_conjTranspose_mul_self R),
      sq_singularValues_eq_eigDesc R hi]
  · rw [singularValues_eq_zero_of_dim_le _ (not_lt.mp hi),
      (Matrix.toEuclideanLin R).singularValues_of_finrank_le (by simpa using not_lt.mp hi)]
    ring

/-- `R R*` has the squared singular values of `R` as well. -/
theorem singularValues_mul_conjTranspose_self {p q : ℕ} (R : Matrix (Fin p) (Fin q) ℂ)
    (i : ℕ) : singularValues (R * Rᴴ) i = (Matrix.toEuclideanLin R).singularValues i ^ 2 := by
  have h := singularValues_conjTranspose_mul_self Rᴴ i
  rw [conjTranspose_conjTranspose] at h
  rw [h, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, MI02.Support.singularValues_adjoint]

/-- Compressing by a contraction lowers every singular value. -/
theorem singularValues_compress_le {p : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin p) ℂ) (hV : ∀ y, ‖Matrix.toEuclideanLin Vᴴ y‖ ≤ ‖y‖) (i : ℕ) :
    singularValues (Vᴴ * X * V) i ≤ singularValues X i := by
  unfold singularValues
  calc (Matrix.toEuclideanLin (Vᴴ * X * V)).singularValues i
      = (Matrix.toEuclideanLin Vᴴ ∘ₗ Matrix.toEuclideanLin (X * V)).singularValues i := by
        rw [Matrix.mul_assoc, Matrix.toLpLin_mul 2 2 2]
    _ ≤ (Matrix.toEuclideanLin (X * V)).singularValues i :=
        MI02.Support.singularValues_mono_of_norm_le _ _ (fun x => hV _) i
    _ = (Matrix.toEuclideanLin Vᴴ ∘ₗ Matrix.toEuclideanLin Xᴴ).singularValues i := by
        rw [← Matrix.toLpLin_mul 2 2 2, ← conjTranspose_mul,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, MI02.Support.singularValues_adjoint]
    _ ≤ (Matrix.toEuclideanLin Xᴴ).singularValues i :=
        MI02.Support.singularValues_mono_of_norm_le _ _ (fun x => hV _) i
    _ = (Matrix.toEuclideanLin X).singularValues i := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, MI02.Support.singularValues_adjoint]

/-- The PSD square root is the real spectral square root. -/
theorem sqrt_eq_cfc_real {D : Matrix (Fin m) (Fin m) ℂ} (hD : D.PosSemidef) :
    CFC.sqrt D = cfc Real.sqrt D := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ D) := continuousOn_matrix_spectrum D hD.1 f
  rw [CFC.sqrt_eq_iff D _ hD.nonneg (cfc_nonneg (fun x _ => Real.sqrt_nonneg x)),
    ← cfc_mul _ _ D (hc _) (hc _)]
  rw [cfc_congr (g := fun x : ℝ => x)
    (fun x hx => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hD.nonneg hx))]
  exact cfc_id' (p := IsSelfAdjoint) ℝ D hD.1

/-- The pseudo-inverse square root. -/
noncomputable def invSqrt (x : ℝ) : ℝ := (Real.sqrt x)⁻¹

/-- Rectangular polar support: `U = sqrt(D) V` with `V* ` a contraction, for `D = U U*`. -/
theorem exists_polar_support {p : ℕ} (U : Matrix (Fin m) (Fin p) ℂ) :
    ∃ V : Matrix (Fin m) (Fin p) ℂ, CFC.sqrt (U * Uᴴ) * V = U ∧
      ∀ y, ‖Matrix.toEuclideanLin Vᴴ y‖ ≤ ‖y‖ := by
  set D := U * Uᴴ with hDdef
  have hD : D.PosSemidef := posSemidef_self_mul_conjTranspose U
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ D) := continuousOn_matrix_spectrum D hD.1 f
  have hspec : ∀ x ∈ spectrum ℝ D, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hD.nonneg hx
  set G := cfc invSqrt D with hGdef
  have hGh : Gᴴ = G := cfc_isHermitian_finite D invSqrt
  set Pr := cfc (fun x => Real.sqrt x * invSqrt x) D with hPrdef
  have hPrh : Prᴴ = Pr := cfc_isHermitian_finite D _
  have hsG : CFC.sqrt D * G = Pr := by
    rw [sqrt_eq_cfc_real hD, hGdef, hPrdef, ← cfc_mul _ _ D (hc _) (hc _)]
  -- The complement of the support projection annihilates `D`, hence `U`.
  have hker : (1 - Pr) * D = 0 := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) D :=
      (cfc_const_one ℝ D).symm
    have hDid : D = cfc (fun x : ℝ => x) D := (cfc_id' (p := IsSelfAdjoint) ℝ D hD.1).symm
    have hmul := cfc_mul (fun x : ℝ => 1 - Real.sqrt x * invSqrt x) (fun x : ℝ => x) D
      (hc _) (hc _)
    rw [← hDid] at hmul
    rw [h1, hPrdef, ← cfc_sub _ _ D (hc _) (hc _), ← hmul]
    rw [cfc_congr (g := fun _ : ℝ => (0 : ℝ)), cfc_const_zero]
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hs : Real.sqrt x ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hspec x hx) (Ne.symm hx0))
      simp [invSqrt, mul_inv_cancel₀ hs]
  have hPU : Pr * U = U := by
    have hB : ((1 - Pr) * U) * ((1 - Pr) * U)ᴴ = 0 := by
      rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPrh,
        show (1 - Pr) * U * (Uᴴ * (1 - Pr)) = (1 - Pr) * D * (1 - Pr) by
          rw [hDdef]; simp only [Matrix.mul_assoc], hker, Matrix.zero_mul]
    have h0 := self_mul_conjTranspose_eq_zero.mp hB
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨G * U, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hsG, hPU]
  · -- `V V* = g(D) D g(D)` is a spectral function bounded by one.
    set Q := cfc (fun x => invSqrt x * x * invSqrt x) D with hQdef
    have hVV : (G * U) * (G * U)ᴴ = Q := by
      have hDid : D = cfc (fun x : ℝ => x) D := (cfc_id' (p := IsSelfAdjoint) ℝ D hD.1).symm
      rw [conjTranspose_mul, hGh, show G * U * (Uᴴ * G) = G * D * G by
        rw [hDdef]; simp only [Matrix.mul_assoc]]
      rw [hDid, hGdef, hQdef, ← cfc_mul _ _ D (hc _) (hc _), ← cfc_mul _ _ D (hc _) (hc _)]
    have hQ1 : Q ≤ 1 := by
      apply cfc_le_one
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0, invSqrt]
      · have hpos : 0 < x := lt_of_le_of_ne (hspec x hx) (Ne.symm hx0)
        have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hpos.le
        have hs0 : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
        have heq : invSqrt x * x * invSqrt x = x / (Real.sqrt x * Real.sqrt x) := by
          simp only [invSqrt]
          field_simp
        rw [heq, hs, div_self hx0]
    intro y
    have hpos : (Matrix.toEuclideanLin (1 - Q)).IsPositive :=
      Matrix.isPositive_toEuclideanLin_iff.mpr (sub_nonneg.mpr hQ1).posSemidef
    have h := hpos.re_inner_nonneg_right y
    have hsq : ‖Matrix.toEuclideanLin (G * U)ᴴ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
        ← LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        ← Matrix.toLpLin_mul 2 2 2, hVV]
      simp only [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply,
        inner_sub_right, map_sub] at h
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

end Proof
