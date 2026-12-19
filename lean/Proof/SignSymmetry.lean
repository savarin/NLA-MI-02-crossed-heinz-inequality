/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Normalization

/-!
# The involutive similarity at the start of MI-02's sign symmetry

Paper lines 183–191. This file verifies the algebraic properties of `K` before its polar
decomposition. Polar and logarithmic consequences are in `PolarDecomposition` and `MatrixLogarithms`;
the logarithmic trace inequality is proved in `LogTraceInequality`.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

/-- The involutive similarity `K = sqrt(H) Z sqrt(H)⁻¹`. -/
def signSimilarity (H Z : Matrix ι ι ℂ) := CFC.sqrt H * Z * (CFC.sqrt H)⁻¹

/-- The square root of a positive definite matrix is invertible. -/
theorem sqrt_isUnit {H : Matrix ι ι ℂ} (hH : H.PosDef) : IsUnit (CFC.sqrt H) :=
  (CFC.isUnit_sqrt_iff H hH.posSemidef.nonneg).mpr hH.isUnit

/-- Similarity preserves the involution, without requiring `Z` to be Hermitian. -/
theorem signSimilarity_mul_self (H Z : Matrix ι ι ℂ) (hH : H.PosDef)
    (hZ : Z * Z = 1) : signSimilarity H Z * signSimilarity H Z = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hH)
  unfold signSimilarity
  calc
    _ = CFC.sqrt H * Z * ((CFC.sqrt H)⁻¹ * CFC.sqrt H) * Z * (CFC.sqrt H)⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = CFC.sqrt H * (Z * Z) * (CFC.sqrt H)⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hZ, Matrix.mul_one, Matrix.mul_nonsing_inv _ hd]

/-- Consequently the similarity is its own nonsingular inverse. -/
theorem signSimilarity_inverse (H Z : Matrix ι ι ℂ) (hH : H.PosDef)
    (hZ : Z * Z = 1) : (signSimilarity H Z)⁻¹ = signSimilarity H Z := by
  exact Matrix.inv_eq_left_inv (signSimilarity_mul_self H Z hH hZ)

/-- The similarity preserves `H` by congruence when `Z` is a Hermitian involution. -/
theorem signSimilarity_congruence (H Z : Matrix ι ι ℂ) (hH : H.PosDef)
    (hZh : Z.IsHermitian) (hZ : Z * Z = 1) :
    signSimilarity H Z * H * (signSimilarity H Z).conjTranspose = H := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hH)
  have hs : (CFC.sqrt H).conjTranspose = CFC.sqrt H :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg H)).star_eq
  have hi : (CFC.sqrt H)⁻¹.conjTranspose = (CFC.sqrt H)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hs]
  have hsq : CFC.sqrt H * CFC.sqrt H = H := by
    simpa only [pow_two] using CFC.sq_sqrt H hH.posSemidef.nonneg
  unfold signSimilarity
  rw [conjTranspose_mul, conjTranspose_mul, hi, hs, hZh.eq]
  calc
    _ = CFC.sqrt H * Z * ((CFC.sqrt H)⁻¹ * H * (CFC.sqrt H)⁻¹) * Z * CFC.sqrt H := by
      simp only [Matrix.mul_assoc]
    _ = CFC.sqrt H * Z * 1 * Z * CFC.sqrt H := by
      congr 3
      calc
        _ = (CFC.sqrt H)⁻¹ * (CFC.sqrt H * CFC.sqrt H) * (CFC.sqrt H)⁻¹ :=
          congrArg (fun M : Matrix ι ι ℂ => (CFC.sqrt H)⁻¹ * M * (CFC.sqrt H)⁻¹) hsq.symm
        _ = 1 := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul,
            Matrix.mul_nonsing_inv _ hd]
    _ = H := by
      rw [Matrix.mul_one, Matrix.mul_assoc (CFC.sqrt H) Z Z, hZ, Matrix.mul_one, hsq]

end
end Proof
