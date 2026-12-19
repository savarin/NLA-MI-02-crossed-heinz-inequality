/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SignSymmetry
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-! # The normalized square-root factors and product in MI-02 -/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

/-- The square roots of `D` and `H = I + 2D` commute. -/
theorem sqrt_normalH_commute (D : Matrix ι ι ℂ) :
    Commute (CFC.sqrt D) (CFC.sqrt (normalH D)) := by
  have h : Commute (normalH D) D := by
    change (1 + D + D) * D = D * (1 + D + D)
    noncomm_ring
  simpa only [CFC.sqrt_eq_cfc] using
    (h.cfc_nnreal NNReal.sqrt).symm.cfc_nnreal NNReal.sqrt

/-- The paper's `L` equals the product of the square root of `D` and inverse square root of `H`. -/
theorem normalL_eq_sqrt_mul_inverse (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    normalL D = CFC.sqrt D * (CFC.sqrt (normalH D))⁻¹ := by
  let A := CFC.sqrt D
  let B := CFC.sqrt (normalH D)
  have hBunit : IsUnit B := sqrt_isUnit (normalH_posDef hD)
  have hBpos : B.PosDef :=
    (show (0 : Matrix ι ι ℂ) ≤ B from CFC.sqrt_nonneg _).posSemidef.posDef_iff_isUnit.mpr hBunit
  have hc : Commute A B := sqrt_normalH_commute D
  have hci : Commute A B⁻¹ := commute_matrix_inverse hBunit hc
  have hpos : 0 ≤ A * B⁻¹ := Commute.mul_nonneg (CFC.sqrt_nonneg D) hBpos.inv.posSemidef.nonneg hci
  have hBi : B⁻¹ * B⁻¹ = (normalH D)⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self _ (normalH_posDef hD).posSemidef.nonneg]
  apply CFC.sqrt_unique (hb := hpos)
  change (A * B⁻¹) * (A * B⁻¹) = D * (normalH D)⁻¹
  calc
    _ = A * (B⁻¹ * A) * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * (A * B⁻¹) * B⁻¹ := by rw [← hci.eq]
    _ = (A * A) * (B⁻¹ * B⁻¹) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hBi, CFC.sqrt_mul_sqrt_self D hD.nonneg]

/-- Cancellation of the inverse square root holds also when `D` is singular. -/
theorem normalL_mul_sqrtH (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    normalL D * CFC.sqrt (normalH D) = CFC.sqrt D := by
  rw [normalL_eq_sqrt_mul_inverse D hD, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (sqrt_isUnit (normalH_posDef hD))), Matrix.mul_one]

/-- The other factor order has the same cancellation. -/
theorem sqrtH_mul_normalL (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    CFC.sqrt (normalH D) * normalL D = CFC.sqrt D := by
  rw [normalL_eq_sqrt_mul_inverse D hD, ← Matrix.mul_assoc,
    ← (sqrt_normalH_commute D).eq, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (sqrt_isUnit (normalH_posDef hD))), Matrix.mul_one]

/-- The square normalization removes `H` on the right. -/
theorem normalL_sq_mul_H (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    normalL D * normalL D * normalH D = D := by
  have hL2 : normalL D * normalL D = D * (normalH D)⁻¹ := by
    change CFC.sqrt _ * CFC.sqrt _ = _
    rw [← matrixF_matrixF D hD]
    exact CFC.sqrt_mul_sqrt_self _ (matrixF_posSemidef _ (matrixF_posSemidef D hD)).nonneg
  rw [hL2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (normalH_posDef hD).isUnit), Matrix.mul_one]

/-- The Hermitian normalized factor, using the equivalent unscaled denominator. -/
def normalPsi (D Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  CFC.sqrt (normalH D) * (1 + D + Z * D * Z)⁻¹ * CFC.sqrt (normalH D) - 1

/-- The original rational sandwich. -/
def normalX (D Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  CFC.sqrt D * (1 + D + Z * D * Z)⁻¹ * (D - Z * D * Z) * CFC.sqrt D

/-- The normalized product identity `X = L Psi L H`. -/
theorem normalized_product_eq (D Z : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (hM : IsUnit (1 + D + Z * D * Z)) :
    normalX D Z = normalL D * normalPsi D Z * normalL D * normalH D := by
  let A := CFC.sqrt D
  let B := CFC.sqrt (normalH D)
  let M := 1 + D + Z * D * Z
  have hm : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hBA : Commute B A := (sqrt_normalH_commute D).symm
  have hHA : Commute (normalH D) A := by
    have h : Commute (normalH D) D := by
      change (1 + D + D) * D = D * (1 + D + D)
      noncomm_ring
    simpa only [A, CFC.sqrt_eq_cfc] using (h.symm.cfc_nnreal NNReal.sqrt).symm
  have hdiff : D - Z * D * Z = normalH D - M := by dsimp [normalH, M]; abel
  have hright : B * normalL D * normalH D = A * normalH D := by
    rw [sqrtH_mul_normalL D hD]
  have hlhs : normalX D Z = A * M⁻¹ * A * normalH D - D := by
    change A * M⁻¹ * (D - Z * D * Z) * A = _
    rw [hdiff, Matrix.mul_sub, Matrix.sub_mul]
    have hcancel : A * M⁻¹ * M * A = D := by
      rw [Matrix.mul_assoc A M⁻¹ M, hm, Matrix.mul_one, CFC.sqrt_mul_sqrt_self D hD.nonneg]
    rw [hcancel]
    congr 1
    rw [Matrix.mul_assoc (A * M⁻¹), hHA.eq]
    simp only [Matrix.mul_assoc]
  rw [hlhs]
  unfold normalPsi
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one]
  rw [normalL_sq_mul_H D hD]
  congr 1
  symm
  calc
    _ = (normalL D * B) * M⁻¹ * (B * normalL D * normalH D) := by
      simp only [B, M, Matrix.mul_assoc]
    _ = A * M⁻¹ * (A * normalH D) := by rw [normalL_mul_sqrtH D hD, hright]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The rational sandwich denominator is definite for a Hermitian sign matrix. -/
theorem normal_denominator_posDef (D Z : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (hZ : Z.IsHermitian) : (1 + D + Z * D * Z).PosDef := by
  have hz := hD.mul_mul_conjTranspose_same Z
  rw [hZ.eq] at hz
  exact (Matrix.PosDef.one.add_posSemidef hD).add_posSemidef hz

/-- The normalized product identity with only its mathematical positivity hypotheses. -/
theorem normalized_product_eq_of_posSemidef (D Z : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (hZ : Z.IsHermitian) :
    normalX D Z = normalL D * normalPsi D Z * normalL D * normalH D := by
  exact normalized_product_eq D Z hD (normal_denominator_posDef D Z hD hZ).isUnit

/-- The normalized factor is Hermitian. -/
theorem normalPsi_isHermitian (D Z : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (hZ : Z.IsHermitian) : (normalPsi D Z).IsHermitian := by
  have hs : (CFC.sqrt (normalH D)).conjTranspose = CFC.sqrt (normalH D) :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hm := (normal_denominator_posDef D Z hD hZ).inv.posSemidef.isHermitian
  change (normalPsi D Z).conjTranspose = normalPsi D Z
  rw [normalPsi, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hs, hm.eq,
    conjTranspose_one]
  simp only [Matrix.mul_assoc]

/-- The unscaled denominator is half the denominator in the original definition of `Psi`. -/
theorem normalH_add_conjugate (D Z : Matrix ι ι ℂ) (hZ : Z * Z = 1) :
    normalH D + Z * normalH D * Z = (2 : ℂ) • (1 + D + Z * D * Z) := by
  simp only [normalH, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hZ,
    two_smul]
  abel

end
end Proof
