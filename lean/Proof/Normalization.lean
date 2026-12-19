/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Dilation
public import Mathlib.Tactic.NoncommRing

/-!
# Rational normalization identities in MI-02

Paper lines 165–179. These identities use the nonsingular matrix inverse and include singular
positive semidefinite inputs. The square-root factorization and polar symmetry remain separate.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

/-- Matrix version of `f(x) = x/(1+x)`. -/
def matrixF (D : Matrix ι ι ℂ) := D * (1 + D)⁻¹

/-- Matrix version of `d(x) = x²/(1+x)`. -/
def matrixD (D : Matrix ι ι ℂ) := D ^ 2 * (1 + D)⁻¹

/-- The positive definite matrix `H = I + 2D`, written without scalar ambiguity. -/
def normalH (D : Matrix ι ι ℂ) := 1 + D + D

/-- The shifted denominator is always invertible for positive semidefinite input. -/
theorem one_add_isUnit {D : Matrix ι ι ℂ} (hD : D.PosSemidef) :
    IsUnit (1 + D) := (Matrix.PosDef.one.add_posSemidef hD).isUnit

omit [Fintype ι] in
/-- The normalization matrix is positive definite. -/
theorem normalH_posDef {D : Matrix ι ι ℂ} (hD : D.PosSemidef) :
    (normalH D).PosDef := by
  simpa only [normalH, add_assoc] using Matrix.PosDef.one.add_posSemidef (hD.add hD)

/-- `f(D)` commutes with its original argument. -/
theorem matrixF_commute (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    Commute D (matrixF D) := by
  have h : Commute D (1 + D) := by change D * (1 + D) = (1 + D) * D; noncomm_ring
  exact (Commute.refl D).mul_right (commute_matrix_inverse (one_add_isUnit hD) h)

/-- The elementary relation `d(D) = D f(D)`. -/
theorem matrixD_eq_mul (D : Matrix ι ι ℂ) : matrixD D = D * matrixF D := by
  simp only [matrixD, matrixF, pow_two, Matrix.mul_assoc]

/-- The numerator `I - T` is the first resolvent. -/
theorem one_sub_matrixF (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    1 - matrixF D = (1 + D)⁻¹ := by
  have hi := Matrix.mul_nonsing_inv (1 + D)
    ((Matrix.isUnit_iff_isUnit_det _).mp (one_add_isUnit hD))
  have hs : (1 + D)⁻¹ + matrixF D = 1 := by
    simpa only [Matrix.add_mul, Matrix.one_mul, matrixF] using hi
  exact (eq_sub_iff_add_eq.mpr hs).symm

/-- The denominator `I + T` factors through `H`. -/
theorem one_add_matrixF (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    1 + matrixF D = normalH D * (1 + D)⁻¹ := by
  have hi := Matrix.mul_nonsing_inv (1 + D)
    ((Matrix.isUnit_iff_isUnit_det _).mp (one_add_isUnit hD))
  calc
    1 + matrixF D = (1 + D) * (1 + D)⁻¹ + D * (1 + D)⁻¹ := by rw [hi, matrixF]
    _ = normalH D * (1 + D)⁻¹ := by unfold normalH; noncomm_ring

/-- The inverse of `I + T` has an explicit nonsingular factorization. -/
theorem one_add_matrixF_inverse (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    (1 + matrixF D)⁻¹ = (1 + D) * (normalH D)⁻¹ := by
  rw [one_add_matrixF D hD]
  apply Matrix.inv_eq_right_inv
  have hA := Matrix.nonsing_inv_mul (1 + D)
    ((Matrix.isUnit_iff_isUnit_det _).mp (one_add_isUnit hD))
  have hH := Matrix.mul_nonsing_inv (normalH D)
    ((Matrix.isUnit_iff_isUnit_det _).mp (normalH_posDef hD).isUnit)
  calc
    _ = normalH D * ((1 + D)⁻¹ * (1 + D)) * (normalH D)⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA, Matrix.mul_one, hH]

/-- The rational coordinate of `T` is `D H⁻¹`, the square of the paper's `L`. -/
theorem matrixF_matrixF (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    matrixF (matrixF D) = D * (normalH D)⁻¹ := by
  have hA := Matrix.nonsing_inv_mul (1 + D)
    ((Matrix.isUnit_iff_isUnit_det _).mp (one_add_isUnit hD))
  change matrixF D * (1 + matrixF D)⁻¹ = D * (normalH D)⁻¹
  rw [one_add_matrixF_inverse D hD]
  unfold matrixF
  calc
    _ = D * ((1 + D)⁻¹ * (1 + D)) * (normalH D)⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hA, Matrix.mul_one]

/-- The Cayley expression in `T` equals `R = H⁻¹`. -/
theorem normal_inverse_cayley (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    (normalH D)⁻¹ = (1 - matrixF D) * (1 + matrixF D)⁻¹ := by
  rw [one_sub_matrixF D hD, one_add_matrixF_inverse D hD, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (1 + D)
      ((Matrix.isUnit_iff_isUnit_det _).mp (one_add_isUnit hD)), Matrix.one_mul]

/-- The rational spectral target transforms as `d(D) = H d(T)`. -/
theorem matrixD_normalized (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    matrixD D = normalH D * matrixD (matrixF D) := by
  have hHD : Commute (normalH D) D := by
    change (1 + D + D) * D = D * (1 + D + D)
    noncomm_ring
  have hHA : Commute (normalH D) (1 + D) := by
    change (1 + D + D) * (1 + D) = (1 + D) * (1 + D + D)
    noncomm_ring
  have hHi := commute_matrix_inverse (one_add_isUnit hD) hHA
  have hAi := commute_matrix_inverse (one_add_isUnit hD)
    (show Commute D (1 + D) by change D * (1 + D) = (1 + D) * D; noncomm_ring)
  have hH := Matrix.mul_nonsing_inv (normalH D)
    ((Matrix.isUnit_iff_isUnit_det _).mp (normalH_posDef hD).isUnit)
  rw [matrixD_eq_mul (matrixF D), matrixF_matrixF D hD]
  unfold matrixF
  calc
    matrixD D = D * (D * (1 + D)⁻¹) := matrixD_eq_mul D
    _ = D * ((1 + D)⁻¹ * D) := by rw [hAi.eq]
    _ = (D * (1 + D)⁻¹ * D) * (normalH D * (normalH D)⁻¹) := by
      rw [hH, Matrix.mul_one, Matrix.mul_assoc]
    _ = normalH D * (D * (1 + D)⁻¹ * (D * (normalH D)⁻¹)) := by
      calc
        _ = D * ((1 + D)⁻¹ * (D * (normalH D * (normalH D)⁻¹))) := by
          simp only [Matrix.mul_assoc]
        _ = D * ((1 + D)⁻¹ * (normalH D * (D * (normalH D)⁻¹))) := by
          rw [← Matrix.mul_assoc D (normalH D), ← hHD.eq, Matrix.mul_assoc]
        _ = D * (normalH D * ((1 + D)⁻¹ * (D * (normalH D)⁻¹))) := by
          rw [← Matrix.mul_assoc (1 + D)⁻¹ (normalH D), ← hHi.eq, Matrix.mul_assoc]
        _ = _ := by
          rw [← Matrix.mul_assoc D (normalH D), ← hHD.eq]
          simp only [Matrix.mul_assoc]

/-- The rational coordinate of a positive semidefinite matrix is positive semidefinite. -/
theorem matrixF_posSemidef (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    (matrixF D).PosSemidef := by
  have hs : (CFC.sqrt D).conjTranspose = CFC.sqrt D :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)).star_eq
  have h := (Matrix.PosDef.one.add_posSemidef hD).inv.posSemidef
    |>.conjTranspose_mul_mul_same (CFC.sqrt D)
  simpa only [hs, sqrt_resolvent_sqrt D hD, matrixF] using h

/-- Its distance below the identity is positive definite. -/
theorem one_sub_matrixF_posDef (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    (1 - matrixF D).PosDef := by
  rw [one_sub_matrixF D hD]
  exact (Matrix.PosDef.one.add_posSemidef hD).inv

/-- The rational target is positive semidefinite. -/
theorem matrixD_posSemidef (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    (matrixD D).PosSemidef := by
  have hc := commute_matrix_inverse (one_add_isUnit hD)
    (show Commute D (1 + D) by change D * (1 + D) = (1 + D) * D; noncomm_ring)
  have h := (Matrix.PosDef.one.add_posSemidef hD).inv.posSemidef
    |>.conjTranspose_mul_mul_same D
  have heq : D * (1 + D)⁻¹ * D = matrixD D := by
    rw [Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc]
    simp only [matrixD, pow_two]
  simpa only [hD.isHermitian.eq, heq] using h

/-- The paper's square-root normalization factor. -/
def normalL (D : Matrix ι ι ℂ) := CFC.sqrt (D * (normalH D)⁻¹)

/-- The square of `L` is precisely `f(T)`. -/
theorem normalL_sq (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    normalL D ^ 2 = matrixF (matrixF D) := by
  unfold normalL
  rw [← matrixF_matrixF D hD]
  exact CFC.sq_sqrt _ (matrixF_posSemidef _ (matrixF_posSemidef D hD)).nonneg

end
end Proof
