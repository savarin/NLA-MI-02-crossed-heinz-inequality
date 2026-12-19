/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.HyperbolicSign

/-! # The normalized factor is the Cayley transform of the polar Gram matrix -/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of the involutive similarity in square-root coordinates. -/
theorem signSimilarity_gram (H Z : Matrix ι ι ℂ) (hH : H.PosDef)
    (hZ : Z.IsHermitian) :
    (signSimilarity H Z).conjTranspose * signSimilarity H Z =
      (CFC.sqrt H)⁻¹ * Z * H * Z * (CFC.sqrt H)⁻¹ := by
  have hs : (CFC.sqrt H).conjTranspose = CFC.sqrt H :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg H)).star_eq
  have hi : (CFC.sqrt H)⁻¹.conjTranspose = (CFC.sqrt H)⁻¹ := by
    rw [conjTranspose_nonsing_inv, hs]
  unfold signSimilarity
  rw [conjTranspose_mul, conjTranspose_mul, hi, hs, hZ.eq]
  calc
    _ = (CFC.sqrt H)⁻¹ * Z * (CFC.sqrt H * CFC.sqrt H) * Z * (CFC.sqrt H)⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]

/-- The Cayley denominator is a congruence of the original normalization denominator. -/
theorem signSimilarity_one_add_gram (H Z : Matrix ι ι ℂ) (hH : H.PosDef)
    (hZ : Z.IsHermitian) :
    1 + (signSimilarity H Z).conjTranspose * signSimilarity H Z =
      (CFC.sqrt H)⁻¹ * (H + Z * H * Z) * (CFC.sqrt H)⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hH)
  have hcancel : (CFC.sqrt H)⁻¹ * H * (CFC.sqrt H)⁻¹ = 1 := by
    calc
      _ = (CFC.sqrt H)⁻¹ * (CFC.sqrt H * CFC.sqrt H) * (CFC.sqrt H)⁻¹ :=
        congrArg (fun M : Matrix ι ι ℂ => (CFC.sqrt H)⁻¹ * M * (CFC.sqrt H)⁻¹)
          (CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg).symm
      _ = 1 := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul, mul_nonsing_inv _ hd]
  rw [Matrix.mul_add, Matrix.add_mul, hcancel, signSimilarity_gram H Z hH hZ]
  simp only [Matrix.mul_assoc]

/-- Inverse of the Cayley denominator. -/
theorem signSimilarity_cayley_inverse (H Z : Matrix ι ι ℂ) (hH : H.PosDef)
    (hZ : Z.IsHermitian) :
    (1 + (signSimilarity H Z).conjTranspose * signSimilarity H Z)⁻¹ =
      CFC.sqrt H * (H + Z * H * Z)⁻¹ * CFC.sqrt H := by
  rw [signSimilarity_one_add_gram H Z hH hZ, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hH))]
  simp only [Matrix.mul_assoc]

/-- The inverse of the doubled denominator cancels its scalar two. -/
theorem normal_doubled_inverse (D Z : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (hZh : Z.IsHermitian) (hZ : Z * Z = 1) :
    (normalH D + Z * normalH D * Z)⁻¹ = (1 / 2 : ℂ) • (1 + D + Z * D * Z)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [normalH_add_conjugate D Z hZ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (normal_denominator_posDef D Z hD hZh).isUnit)]
  norm_num

/-- The normalized Hermitian factor equals the Cayley transform of `K* K`. -/
theorem normalPsi_eq_cayley (D Z : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (hZh : Z.IsHermitian) (hZ : Z * Z = 1) :
    normalPsi D Z = (2 : ℝ) •
      (1 + (signSimilarity (normalH D) Z).conjTranspose * signSimilarity (normalH D) Z)⁻¹ - 1 := by
  rw [signSimilarity_cayley_inverse (normalH D) Z (normalH_posDef hD) hZh,
    normal_doubled_inverse D Z hD hZh hZ,
    Matrix.mul_smul, Matrix.smul_mul]
  change _ = ((2 : ℂ) • ((1 / 2 : ℂ) •
    (CFC.sqrt (normalH D) * (1 + D + Z * D * Z)⁻¹ * CFC.sqrt (normalH D)))) - 1
  rw [smul_smul]
  norm_num [normalPsi]

/-- The complete normalized hyperbolic tangent identity after polar factorization. -/
theorem normalPsi_eq_tanh (D Z : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (hZh : Z.IsHermitian) (hZ : Z * Z = 1)
    (V : unitary (Matrix ι ι ℂ)) (P : Matrix ι ι ℂ) (hP : P.PosDef)
    (hpolar : signSimilarity (normalH D) Z = (V : Matrix ι ι ℂ) * P) :
    normalPsi D Z = cfc Real.tanh (-CFC.log P) := by
  rw [normalPsi_eq_cayley D Z hD hZh hZ, hpolar, polar_cayley_eq_tanh V P hP]

/-- All normalized sign identities, with the polar logarithm chosen rather than assumed. -/
theorem exists_normalized_polar_sign (D Z : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (hZh : Z.IsHermitian) (hZ : Z * Z = 1) :
    ∃ (V : unitary (Matrix ι ι ℂ)) (G : Matrix ι ι ℂ),
      G.IsHermitian ∧ (V : Matrix ι ι ℂ).IsHermitian ∧
      signSimilarity (normalH D) Z = (V : Matrix ι ι ℂ) * NormedSpace.exp (-G) ∧
      (V : Matrix ι ι ℂ) * G * V = -G ∧
      (V : Matrix ι ι ℂ) * (normalH D)⁻¹ * V =
        NormedSpace.exp G * (normalH D)⁻¹ * NormedSpace.exp G ∧
      normalPsi D Z = cfc Real.tanh G := by
  have hH := normalH_posDef hD
  have hK := signSimilarity_mul_self (normalH D) Z hH hZ
  obtain ⟨V, P, hP, hpolar, hV⟩ :=
    exists_hermitian_unitary_polar_of_involution (signSimilarity (normalH D) Z) hK
  let G := -CFC.log P
  have hG : G.IsHermitian := IsSelfAdjoint.log.neg
  have hVP : ((V : Matrix ι ι ℂ) * P) * (V * P) = 1 := by
    simpa only [← hpolar] using hK
  have hGsign : (V : Matrix ι ι ℂ) * G * V = -G := by
    dsimp only [G]
    rw [Matrix.mul_neg, Matrix.neg_mul, polar_log_sign V P hP hVP]
  have hcong : (V : Matrix ι ι ℂ) * P * normalH D * P * V = normalH D := by
    have h := signSimilarity_congruence (normalH D) Z hH hZh hZ
    rw [hpolar, conjTranspose_mul, hP.isHermitian.eq, hV.eq] at h
    simpa only [Matrix.mul_assoc] using h
  refine ⟨V, G, hG, hV, ?_, hGsign, ?_, ?_⟩
  · dsimp only [G]
    rw [neg_neg, CFC.exp_log P hP.isStrictlyPositive]
    exact hpolar
  · rw [show NormedSpace.exp G = P⁻¹ from exp_neg_log_matrix P hP]
    exact polar_inverse_congruence V P (normalH D) hV hcong
  · exact normalPsi_eq_tanh D Z hD hZh hZ V P hP hpolar

end Proof
