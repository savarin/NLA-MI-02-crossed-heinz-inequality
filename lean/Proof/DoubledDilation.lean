/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Dilation
public import Proof.PolarSupport
public import Proof.RationalMajorization

/-!
# The rational estimate through the doubled dilation

Paper lines 122–126 and 147–166: for `P, Q ≥ 0` and `C = (P+Q)/2`,
`s((f(P) Q + f(Q) P)/2) ≺_w λ(d(C))`. The doubled indices `Fin n ⊕ Fin n` are reindexed to
`Fin (n + n)`, where the normalized inequality applies to `D = U U*` and `Z = diag(I,-I)`.
The rectangular polar support transfers `U* Y U` to `X = sqrt(D) Y sqrt(D)`, and the Gram
matrices `d(D) = R R*` and `d(C) = R* R` share their singular values, padded by zero.
-/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : ℕ}

/-- The column `U` with its doubled rows reindexed by `Fin (n + n)`. -/
noncomputable def doubledColumn (P Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + n)) (Fin n) ℂ :=
  (dilationColumn P Q).submatrix finSumFinEquiv.symm id

/-- The sign involution reindexed by `Fin (n + n)`. -/
def doubledSign (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  (dilationSign n).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem doubledSign_isHermitian : (doubledSign n).IsHermitian :=
  dilationSign_hermitian.submatrix _

theorem doubledSign_mul_self : doubledSign n * doubledSign n = 1 := by
  rw [doubledSign, submatrix_mul_equiv, dilationSign_mul_self, submatrix_one_equiv]

theorem doubledGram_eq (P Q : Matrix (Fin n) (Fin n) ℂ) :
    doubledColumn P Q * (doubledColumn P Q)ᴴ =
      (dilationGram P Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [doubledColumn, conjTranspose_submatrix, dilationGram,
    submatrix_mul _ _ _ id _ Function.bijective_id]

theorem doubledColumn_gram (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) :
    (doubledColumn P Q)ᴴ * doubledColumn P Q = (1 / 2 : ℂ) • (P + Q) := by
  rw [doubledColumn, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  exact dilationColumn_gram P Q hP hQ

/-- The rectangular compression in reindexed coordinates is the rational crossed matrix. -/
theorem doubled_rational_identity (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) :
    let U := doubledColumn P Q
    let D := U * Uᴴ
    let Z := doubledSign n
    Uᴴ * (1 + D + Z * D * Z)⁻¹ * (D - Z * D * Z) * U =
      (1 / 2 : ℂ) • (P * (1 + P)⁻¹ * Q + Q * (1 + Q)⁻¹ * P) := by
  intro U D Z
  have hD : D = (dilationGram P Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
    doubledGram_eq P Q
  have hZDZ : Z * D * Z = (dilationSign n * dilationGram P Q * dilationSign n).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [hD]
    simp only [Z, doubledSign, submatrix_mul_equiv]
  have hden : 1 + D + Z * D * Z = (1 + dilationGram P Q +
      dilationSign n * dilationGram P Q * dilationSign n).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [hZDZ, hD, ← submatrix_one_equiv (α := ℂ) finSumFinEquiv.symm]
    ext i j
    simp only [Matrix.add_apply, Matrix.submatrix_apply]
  have hnum : D - Z * D * Z = (dilationGram P Q -
      dilationSign n * dilationGram P Q * dilationSign n).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [hZDZ, hD]
    ext i j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply]
  rw [hden, hnum, inv_submatrix_equiv]
  simp only [U, doubledColumn, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  exact dilation_rational_identity P Q hP hQ

/-- `d(D)` and `d(C)` have the same singular values, for `D = U U*` and `C = U* U`. -/
theorem singularValues_matrixD_gram {p : ℕ} (U : Matrix (Fin p) (Fin n) ℂ) :
    singularValues (matrixD (U * Uᴴ)) = singularValues (matrixD (Uᴴ * U)) := by
  set C := Uᴴ * U with hCdef
  set D := U * Uᴴ with hDdef
  have hC : C.PosSemidef := posSemidef_conjTranspose_mul_self U
  have hD : D.PosSemidef := posSemidef_self_mul_conjTranspose U
  have hcC (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ C) := continuousOn_matrix_spectrum C hC.1 f
  have huC : IsUnit (1 + C) := one_add_isUnit hC
  have huD : IsUnit (1 + D) := one_add_isUnit hD
  have hdC := (Matrix.isUnit_iff_isUnit_det _).mp huC
  have hdD := (Matrix.isUnit_iff_isUnit_det _).mp huD
  -- Push-through: `U* (1 + U U*)⁻¹ = (1 + U* U)⁻¹ U*`.
  have hpush : Uᴴ * (1 + D)⁻¹ = (1 + C)⁻¹ * Uᴴ := by
    have h : (1 + C) * Uᴴ = Uᴴ * (1 + D) := by
      rw [hCdef, hDdef, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    calc Uᴴ * (1 + D)⁻¹ = (1 + C)⁻¹ * ((1 + C) * Uᴴ) * (1 + D)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdC, Matrix.one_mul]
      _ = (1 + C)⁻¹ * Uᴴ := by
          rw [h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdD,
            Matrix.mul_one]
  -- The square root of `f(C)` as a spectral function of `C`.
  set J := cfc (fun x => Real.sqrt (rationalF x)) C with hJdef
  have hJh : Jᴴ = J := cfc_isHermitian_finite C _
  have hJJ : J * J = matrixF C := by
    rw [hJdef, ← cfc_mul _ _ C (hcC _) (hcC _), ← cfc_rationalF C hC]
    exact cfc_congr (fun x hx => Real.mul_self_sqrt
      (rationalF_nonneg (spectrum_nonneg_of_nonneg hC.nonneg hx)))
  have hCid : C = cfc (fun x : ℝ => x) C := (cfc_id' (p := IsSelfAdjoint) ℝ C hC.1).symm
  have hJC : J * C = C * J := by
    have h1 := cfc_mul (fun x => Real.sqrt (rationalF x)) (fun x : ℝ => x) C (hcC _) (hcC _)
    have h2 := cfc_mul (fun x : ℝ => x) (fun x => Real.sqrt (rationalF x)) C (hcC _) (hcC _)
    rw [← hCid] at h1 h2
    rw [← h1, ← h2]
    congr 1
    funext x
    ring
  set R := U * J with hRdef
  have hRR : R * Rᴴ = matrixD D := by
    rw [hRdef, conjTranspose_mul, hJh, matrixD]
    have hUCU : U * C * Uᴴ = D * D := by
      rw [hCdef, hDdef]
      simp only [Matrix.mul_assoc]
    calc U * J * (J * Uᴴ) = U * (J * J) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * C * ((1 + C)⁻¹ * Uᴴ) := by rw [hJJ, matrixF]; simp only [Matrix.mul_assoc]
      _ = U * C * (Uᴴ * (1 + D)⁻¹) := by rw [hpush]
      _ = D ^ 2 * (1 + D)⁻¹ := by
          rw [pow_two, ← hUCU]
          simp only [Matrix.mul_assoc]
  have hRR' : Rᴴ * R = matrixD C := by
    rw [hRdef, conjTranspose_mul, hJh, matrixD_eq_mul, ← hJJ]
    calc J * Uᴴ * (U * J) = J * C * J := by rw [hCdef]; simp only [Matrix.mul_assoc]
      _ = C * (J * J) := by rw [hJC, Matrix.mul_assoc]
  funext i
  rw [← hRR, ← hRR', singularValues_mul_conjTranspose_self,
    singularValues_conjTranspose_mul_self]

/-- The rational estimate (rat) of the paper, for every Ky Fan sum. -/
theorem crossed_rational_kyFan_le (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) (k : ℕ) :
    kyFan ((1 / 2 : ℂ) • (P * (1 + P)⁻¹ * Q + Q * (1 + Q)⁻¹ * P)) k ≤
      kyFan (matrixD ((1 / 2 : ℂ) • (P + Q))) k := by
  set U := doubledColumn P Q with hUdef
  set D := U * Uᴴ with hDdef
  set Z := doubledSign n with hZdef
  have hD : D.PosSemidef := posSemidef_self_mul_conjTranspose U
  obtain ⟨V, hsqrt, hV⟩ := exists_polar_support U
  have hsD : (CFC.sqrt D)ᴴ = CFC.sqrt D :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)).star_eq
  have hsqrt' : CFC.sqrt D * V = U := hsqrt
  have hid : Uᴴ * (1 + D + Z * D * Z)⁻¹ * (D - Z * D * Z) * U =
      (1 / 2 : ℂ) • (P * (1 + P)⁻¹ * Q + Q * (1 + Q)⁻¹ * P) :=
    doubled_rational_identity P Q hP hQ
  have hM : (1 / 2 : ℂ) • (P * (1 + P)⁻¹ * Q + Q * (1 + Q)⁻¹ * P) = Vᴴ * normalX D Z * V := by
    calc (1 / 2 : ℂ) • (P * (1 + P)⁻¹ * Q + Q * (1 + Q)⁻¹ * P)
        = Uᴴ * (1 + D + Z * D * Z)⁻¹ * (D - Z * D * Z) * U := hid.symm
      _ = (CFC.sqrt D * V)ᴴ * (1 + D + Z * D * Z)⁻¹ * (D - Z * D * Z) *
          (CFC.sqrt D * V) := by rw [hsqrt']
      _ = Vᴴ * normalX D Z * V := by
          rw [conjTranspose_mul, hsD, normalX]
          simp only [Matrix.mul_assoc]
  have hrat := rational_kyFan_le D Z hD doubledSign_isHermitian doubledSign_mul_self k
  have hgram : singularValues (matrixD D) = singularValues (matrixD (Uᴴ * U)) :=
    singularValues_matrixD_gram U
  have hCg : Uᴴ * U = (1 / 2 : ℂ) • (P + Q) := doubledColumn_gram P Q hP hQ
  rw [hCg] at hgram
  have hright : kyFan (matrixD D) k = kyFan (matrixD ((1 / 2 : ℂ) • (P + Q))) k := by
    unfold kyFan
    rw [hgram]
  rw [hright] at hrat
  calc kyFan ((1 / 2 : ℂ) • (P * (1 + P)⁻¹ * Q + Q * (1 + Q)⁻¹ * P)) k
      = ∑ i ∈ range k, singularValues (Vᴴ * normalX D Z * V) i := by rw [hM]; rfl
    _ ≤ ∑ i ∈ range k, singularValues (normalX D Z) i :=
        Finset.sum_le_sum (fun i _ => singularValues_compress_le _ V hV i)
    _ = kyFan (normalX D Z) k := rfl
    _ ≤ _ := hrat

end Proof
