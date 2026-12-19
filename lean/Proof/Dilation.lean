/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The rectangular dilation in MI-02

Paper lines 147–163. The doubled matrix space is indexed by `Fin n ⊕ Fin n`, so block
multiplication is explicit. Polar support and singular-value padding are separate remaining steps.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

noncomputable section

/-- The scalar normalizing the two stacked square roots. -/
def dilationScale : ℂ := (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ)

/-- The rectangular column `U = (sqrt(P), sqrt(Q)) / sqrt(2)`. -/
def dilationColumn (P Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℂ :=
  dilationScale • fromRows (CFC.sqrt P) (CFC.sqrt Q)

/-- The doubled positive Gram matrix `D = U U*`. -/
def dilationGram (P Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  dilationColumn P Q * (dilationColumn P Q).conjTranspose

/-- The sign involution `diag(I,-I)`. -/
def dilationSign (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks 1 0 0 (-1)

/-- The real dilation scalar is self-adjoint. -/
theorem dilationScale_star : star dilationScale = dilationScale := by simp [dilationScale]

/-- Its square is exactly one half. -/
theorem dilationScale_mul_self : dilationScale * dilationScale = (1 / 2 : ℂ) := by
  have hreal : (Real.sqrt (2 : ℝ))⁻¹ * (Real.sqrt (2 : ℝ))⁻¹ = (1 / 2 : ℝ) := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold dilationScale
  rw [← Complex.ofReal_mul, hreal]
  norm_num

/-- The sign matrix is Hermitian. -/
theorem dilationSign_hermitian : (dilationSign n).IsHermitian := by
  change (dilationSign n).conjTranspose = dilationSign n
  simp [dilationSign, fromBlocks_conjTranspose]

/-- The sign matrix is an involution. -/
theorem dilationSign_mul_self : dilationSign n * dilationSign n = 1 := by
  simp [dilationSign, fromBlocks_multiply, fromBlocks_one]

/-- Conjugating by the sign matrix flips exactly the off-diagonal blocks. -/
theorem dilationSign_conjugate (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    dilationSign n * fromBlocks A B C D * dilationSign n = fromBlocks A (-B) (-C) D := by
  simp [dilationSign, fromBlocks_multiply]

/-- The small Gram matrix is the arithmetic mean of the inputs. -/
theorem dilationColumn_gram (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (dilationColumn P Q).conjTranspose * dilationColumn P Q = (1 / 2 : ℂ) • (P + Q) := by
  have hPs : (CFC.sqrt P).conjTranspose = CFC.sqrt P :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq
  have hQs : (CFC.sqrt Q).conjTranspose = CFC.sqrt Q :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Q)).star_eq
  have hP2 : CFC.sqrt P * CFC.sqrt P = P := by
    simpa only [pow_two] using CFC.sq_sqrt P hP.nonneg
  have hQ2 : CFC.sqrt Q * CFC.sqrt Q = Q := by
    simpa only [pow_two] using CFC.sq_sqrt Q hQ.nonneg
  unfold dilationColumn
  rw [conjTranspose_smul, dilationScale_star,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, hPs, hQs,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, dilationScale_mul_self,
    fromCols_mul_fromRows, hP2, hQ2]

/-- The doubled Gram matrix has the paper's four blocks. -/
theorem dilationGram_eq_blocks (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    dilationGram P Q = (1 / 2 : ℂ) •
      fromBlocks P (CFC.sqrt P * CFC.sqrt Q) (CFC.sqrt Q * CFC.sqrt P) Q := by
  have hPs : (CFC.sqrt P).conjTranspose = CFC.sqrt P :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq
  have hQs : (CFC.sqrt Q).conjTranspose = CFC.sqrt Q :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Q)).star_eq
  have hP2 : CFC.sqrt P * CFC.sqrt P = P := by
    simpa only [pow_two] using CFC.sq_sqrt P hP.nonneg
  have hQ2 : CFC.sqrt Q * CFC.sqrt Q = Q := by
    simpa only [pow_two] using CFC.sq_sqrt Q hQ.nonneg
  unfold dilationGram dilationColumn
  rw [conjTranspose_smul, dilationScale_star,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, hPs, hQs,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, dilationScale_mul_self,
    fromRows_mul_fromCols, hP2, hQ2]

/-- Adding the sign-conjugate removes the off-diagonal blocks. -/
theorem dilationGram_add_conjugate (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    dilationGram P Q + dilationSign n * dilationGram P Q * dilationSign n =
      fromBlocks P 0 0 Q := by
  rw [dilationGram_eq_blocks P Q hP hQ, mul_smul_comm, smul_mul_assoc,
    dilationSign_conjugate]
  ext (i | i) (j | j) <;> simp [Matrix.smul_apply] <;> ring

/-- Subtracting the sign-conjugate retains exactly the two off-diagonal products. -/
theorem dilationGram_sub_conjugate (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    dilationGram P Q - dilationSign n * dilationGram P Q * dilationSign n =
      fromBlocks 0 (CFC.sqrt P * CFC.sqrt Q) (CFC.sqrt Q * CFC.sqrt P) 0 := by
  rw [dilationGram_eq_blocks P Q hP hQ, mul_smul_comm, smul_mul_assoc,
    dilationSign_conjugate]
  ext (i | i) (j | j) <;> simp [Matrix.smul_apply] <;> ring

/-- The doubled Gram matrix is positive semidefinite, including singular inputs. -/
theorem dilationGram_posSemidef (P Q : Matrix (Fin n) (Fin n) ℂ) :
    (dilationGram P Q).PosSemidef := by
  exact Matrix.posSemidef_self_mul_conjTranspose (dilationColumn P Q)

/-- Adding the identity makes the doubled denominator block diagonal. -/
theorem dilation_denominator_eq_blocks (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    1 + dilationGram P Q + dilationSign n * dilationGram P Q * dilationSign n =
      fromBlocks (1 + P) 0 0 (1 + Q) := by
  rw [add_assoc, dilationGram_add_conjugate P Q hP hQ, ← fromBlocks_one,
    fromBlocks_add]
  simp only [add_zero]

/-- The inverse denominator is the pair of separate resolvents. -/
theorem dilation_inverse_eq_blocks (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (1 + dilationGram P Q + dilationSign n * dilationGram P Q * dilationSign n)⁻¹ =
      fromBlocks (1 + P)⁻¹ 0 0 (1 + Q)⁻¹ := by
  have hPi : IsUnit (1 + P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef hP).isUnit
  have hQi : IsUnit (1 + Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef hQ).isUnit
  rw [dilation_denominator_eq_blocks P Q hP hQ]
  apply Matrix.inv_eq_right_inv
  simp [fromBlocks_multiply, Matrix.mul_nonsing_inv _ hPi,
    Matrix.mul_nonsing_inv _ hQi, fromBlocks_one]

/-- Commutation with an invertible matrix passes to its nonsingular inverse. -/
theorem commute_matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S A : Matrix ι ι ℂ}
    (hS : IsUnit S) (h : Commute A S) : Commute A S⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hS
  change A * S⁻¹ = S⁻¹ * A
  calc
    A * S⁻¹ = S⁻¹ * (S * A) * S⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
    _ = S⁻¹ * (A * S) * S⁻¹ := by rw [← h.eq]
    _ = S⁻¹ * A := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (S⁻¹ * A),
        Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]

/-- A square root can be moved through the resolvent and paired with itself. -/
theorem sqrt_resolvent_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.PosSemidef) :
    CFC.sqrt P * (1 + P)⁻¹ * CFC.sqrt P = P * (1 + P)⁻¹ := by
  have hsq : CFC.sqrt P * CFC.sqrt P = P := by
    simpa only [pow_two] using CFC.sq_sqrt P hP.nonneg
  have hc : Commute (CFC.sqrt P) (1 + P) := by
    change CFC.sqrt P * (1 + P) = (1 + P) * CFC.sqrt P
    calc
      _ = CFC.sqrt P + CFC.sqrt P * (CFC.sqrt P * CFC.sqrt P) := by
        rw [Matrix.mul_add, Matrix.mul_one, hsq]
      _ = CFC.sqrt P + (CFC.sqrt P * CFC.sqrt P) * CFC.sqrt P := by
        rw [Matrix.mul_assoc]
      _ = _ := by rw [hsq, Matrix.add_mul, Matrix.one_mul]
  have hi := commute_matrix_inverse (Matrix.PosDef.one.add_posSemidef hP).isUnit hc
  rw [hi.eq, Matrix.mul_assoc, hsq]
  exact (commute_matrix_inverse (Matrix.PosDef.one.add_posSemidef hP).isUnit
    (show Commute P (1 + P) by change P * (1 + P) = (1 + P) * P; noncomm_ring)).eq.symm

/-- The rectangular compression is the rational crossed expression of the paper. -/
theorem dilation_rational_identity (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (dilationColumn P Q).conjTranspose *
      (1 + dilationGram P Q + dilationSign n * dilationGram P Q * dilationSign n)⁻¹ *
      (dilationGram P Q - dilationSign n * dilationGram P Q * dilationSign n) *
      dilationColumn P Q =
      (1 / 2 : ℂ) • (P * (1 + P)⁻¹ * Q + Q * (1 + Q)⁻¹ * P) := by
  have hPs : (CFC.sqrt P).conjTranspose = CFC.sqrt P :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq
  have hQs : (CFC.sqrt Q).conjTranspose = CFC.sqrt Q :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Q)).star_eq
  have hP2 : CFC.sqrt P * CFC.sqrt P = P := by
    simpa only [pow_two] using CFC.sq_sqrt P hP.nonneg
  have hQ2 : CFC.sqrt Q * CFC.sqrt Q = Q := by
    simpa only [pow_two] using CFC.sq_sqrt Q hQ.nonneg
  rw [dilation_inverse_eq_blocks P Q hP hQ, dilationGram_sub_conjugate P Q hP hQ]
  unfold dilationColumn
  rw [conjTranspose_smul, dilationScale_star,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, hPs, hQs,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, dilationScale_mul_self,
    fromCols_mul_fromBlocks, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [sqrt_resolvent_sqrt P hP, sqrt_resolvent_sqrt Q hQ]
  simp only [Matrix.mul_assoc, hP2, hQ2]
  exact add_comm _ _

end
end Proof
