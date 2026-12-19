/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SignSymmetry

/-!
# Invertible polar decomposition for MI-02

The finite-dimensional polar factorization and its uniqueness, used at paper lines 183–191.
All inverses in this file are nonsingular matrix inverses.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

/-- Invertible complex matrices admit a unitary factor and a positive definite right factor. -/
theorem exists_unitary_polar (M : Matrix ι ι ℂ) (hM : IsUnit M) :
    ∃ (U : unitary (Matrix ι ι ℂ)) (P : Matrix ι ι ℂ), P.PosDef ∧ M = (U : Matrix ι ι ℂ) * P := by
  let P := CFC.sqrt (M.conjTranspose * M)
  have hgram : (M.conjTranspose * M).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self M (Matrix.mulVec_injective_of_isUnit hM)
  have hP : P.PosDef := by
    exact (CFC.sqrt_nonneg _).posSemidef.posDef_iff_isUnit.mpr (sqrt_isUnit hgram)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hPs : P.conjTranspose = P := hP.isHermitian.eq
  have hsq : P * P = M.conjTranspose * M :=
    CFC.sqrt_mul_sqrt_self _ hgram.posSemidef.nonneg
  let U := M * P⁻¹
  have hU : U.conjTranspose * U = 1 := by
    have hi : P⁻¹.conjTranspose = P⁻¹ := by rw [conjTranspose_nonsing_inv, hPs]
    change (M * P⁻¹).conjTranspose * (M * P⁻¹) = 1
    rw [conjTranspose_mul, hi]
    calc
      _ = P⁻¹ * (M.conjTranspose * M) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (P * P) * P⁻¹ := congrArg (fun X => P⁻¹ * X * P⁻¹) hsq.symm
      _ = 1 := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul, mul_nonsing_inv _ hd]
  let W : unitary (Matrix ι ι ℂ) := ⟨U, by
    change U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1
    exact ⟨hU, mul_eq_one_comm.mp hU⟩⟩
  refine ⟨W, P, hP, ?_⟩
  change M = M * P⁻¹ * P
  rw [Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]

/-- The positive right factor of a polar decomposition is unique. -/
theorem polar_positive_unique (U V : unitary (Matrix ι ι ℂ))
    (P Q : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : (U : Matrix ι ι ℂ) * P = (V : Matrix ι ι ℂ) * Q) : P = Q := by
  have he (W : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
      ((W : Matrix ι ι ℂ) * X).conjTranspose * (W * X) = X * X := by
    have hW : (W : Matrix ι ι ℂ).conjTranspose * W = 1 := Unitary.coe_star_mul_self W
    rw [conjTranspose_mul, hX.eq]
    calc
      _ = X * ((W : Matrix ι ι ℂ).conjTranspose * W) * X := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]
  have hs := congrArg (fun M : Matrix ι ι ℂ => M.conjTranspose * M) h
  have hsq : P * P = Q * Q := by
    rw [he U P hP.isHermitian, he V Q hQ.isHermitian] at hs
    exact hs
  exact (CFC.mul_self_eq_mul_self_iff P Q hP.nonneg hQ.nonneg).mp hsq

/-- The unitary factor is unique when the positive right factor is invertible. -/
theorem polar_unitary_unique (U V : unitary (Matrix ι ι ℂ))
    (P Q : Matrix ι ι ℂ) (hP : P.PosDef) (hQ : Q.PosSemidef)
    (h : (U : Matrix ι ι ℂ) * P = (V : Matrix ι ι ℂ) * Q) : U = V := by
  have hPQ := polar_positive_unique U V P Q hP.posSemidef hQ h
  subst Q
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  apply Subtype.ext
  have hh := congrArg (fun M : Matrix ι ι ℂ => M * P⁻¹) h
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one] using hh

/-- The unitary polar factor of an involution is Hermitian. -/
theorem polar_unitary_hermitian_of_involution
    (U : unitary (Matrix ι ι ℂ)) (P : Matrix ι ι ℂ) (hP : P.PosDef)
    (h : ((U : Matrix ι ι ℂ) * P) * (U * P) = 1) :
    (U : Matrix ι ι ℂ).IsHermitian := by
  let Q := (U : Matrix ι ι ℂ) * P⁻¹ * (U : Matrix ι ι ℂ).conjTranspose
  have hQ : Q.PosDef := hP.inv.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit (Unitary.isUnit_coe (U := U)))
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hU : (U : Matrix ι ι ℂ).conjTranspose * U = 1 := Unitary.coe_star_mul_self U
  have hU' : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ).conjTranspose = 1 :=
    Unitary.coe_mul_star_self U
  have hi : ((U : Matrix ι ι ℂ) * P) * (P⁻¹ * (U : Matrix ι ι ℂ).conjTranspose) = 1 := by
    calc
      _ = (U : Matrix ι ι ℂ) * (P * P⁻¹) * (U : Matrix ι ι ℂ).conjTranspose := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hd, Matrix.mul_one, hU']
  have hfact : (U : Matrix ι ι ℂ) * P = (star U : unitary (Matrix ι ι ℂ)) * Q := by
    calc
      _ = P⁻¹ * (U : Matrix ι ι ℂ).conjTranspose := Matrix.right_inv_eq_right_inv h hi
      _ = (U : Matrix ι ι ℂ).conjTranspose * Q := by
        dsimp only [Q]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ = _ := rfl
  have heq := polar_unitary_unique U (star U) P Q hP hQ.posSemidef hfact
  change (U : Matrix ι ι ℂ).conjTranspose = U
  exact congrArg (fun W : unitary (Matrix ι ι ℂ) => (W : Matrix ι ι ℂ)) heq.symm

/-- Apply the polar existence theorem to an arbitrary involution. -/
theorem exists_hermitian_unitary_polar_of_involution (K : Matrix ι ι ℂ)
    (hK : K * K = 1) :
    ∃ (V : unitary (Matrix ι ι ℂ)) (P : Matrix ι ι ℂ),
      P.PosDef ∧ K = (V : Matrix ι ι ℂ) * P ∧ (V : Matrix ι ι ℂ).IsHermitian := by
  have hunit : IsUnit K := ⟨⟨K, K, hK, hK⟩, rfl⟩
  obtain ⟨V, P, hP, heq⟩ := exists_unitary_polar K hunit
  refine ⟨V, P, hP, heq, polar_unitary_hermitian_of_involution V P hP ?_⟩
  simpa only [← heq] using hK

/-- The polar involution conjugates the positive factor to its inverse. -/
theorem polar_positive_inverse_of_involution
    (V : unitary (Matrix ι ι ℂ)) (P : Matrix ι ι ℂ)
    (h : ((V : Matrix ι ι ℂ) * P) * (V * P) = 1) :
    (V : Matrix ι ι ℂ) * P * V = P⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_left_inv
  simpa only [Matrix.mul_assoc] using h

/-- Inverting a polar congruence gives the paper's relation for `R = H⁻¹`. -/
theorem polar_inverse_congruence (V : unitary (Matrix ι ι ℂ))
    (P H : Matrix ι ι ℂ) (hV : (V : Matrix ι ι ℂ).IsHermitian)
    (h : (V : Matrix ι ι ℂ) * P * H * P * V = H) :
    (V : Matrix ι ι ℂ) * H⁻¹ * V = P⁻¹ * H⁻¹ * P⁻¹ := by
  have hstar : star (V : Matrix ι ι ℂ) = V := hV.eq
  have hVV : (V : Matrix ι ι ℂ) * V = 1 := by
    simpa only [hstar] using Unitary.coe_star_mul_self V
  have hi : (V : Matrix ι ι ℂ)⁻¹ = V := Matrix.inv_eq_left_inv hVV
  have hinv := congrArg (fun M : Matrix ι ι ℂ => M⁻¹) h
  simp only [Matrix.mul_inv_rev, hi] at hinv
  have hs := congrArg (fun M : Matrix ι ι ℂ => (V : Matrix ι ι ℂ) * M * V) hinv
  have hleft (X : Matrix ι ι ℂ) : (V : Matrix ι ι ℂ) * (V * X) = X := by
    rw [← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hright (X : Matrix ι ι ℂ) : X * (V : Matrix ι ι ℂ) * V = X := by
    rw [Matrix.mul_assoc, hVV, Matrix.mul_one]
  have heq : P⁻¹ * H⁻¹ * P⁻¹ = (V : Matrix ι ι ℂ) * H⁻¹ * V := by
    simpa only [Matrix.mul_assoc, hleft, ← Matrix.mul_assoc _ (V : Matrix ι ι ℂ)
      (V : Matrix ι ι ℂ), hright] using hs
  exact heq.symm

end
end Proof
