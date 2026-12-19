/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SymmetricGauge
public import Proof.SingularValueDecomposition
public import Proof.SingularValueBasics
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Singular-value weak majorization controls every unitarily invariant norm -/

@[expose] public section

namespace Proof

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : ℕ}

/-- Real vectors embedded as complex diagonal matrices. -/
def realDiagonalLinearMap : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun x := diagonal (fun i => (x i : ℂ))
  map_add' x y := by
    ext i j
    by_cases h : i = j <;> simp [h]
  map_smul' r x := by
    ext i j
    by_cases h : i = j <;> simp [h, Complex.real_smul]

/-- The supplied matrix norm regarded as a complex seminorm. -/
def matrixSeminorm (N : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hN : IsUnitarilyInvariantNorm N) : Seminorm ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun := N
  map_zero' := (hN.eq_zero_iff 0).mpr rfl
  add_le' := hN.add_le
  neg' X := by
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using hN.smul (-1) X
  smul' := hN.smul

/-- The real diagonal seminorm of an arbitrary unitarily invariant matrix norm. -/
noncomputable def realDiagonalSeminorm (N : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hN : IsUnitarilyInvariantNorm N) : Seminorm ℝ (Fin n → ℝ) :=
  ((matrixSeminorm N hN).restrictScalars ℝ).comp realDiagonalLinearMap

/-- Absolute values on a real diagonal are implemented by a diagonal unitary. -/
theorem realDiagonalSeminorm_abs (N : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hN : IsUnitarilyInvariantNorm N) (x : Fin n → ℝ) :
    realDiagonalSeminorm N hN (fun i => |x i|) = realDiagonalSeminorm N hN x := by
  let s : Fin n → ℂ := fun i => if 0 ≤ x i then 1 else -1
  let S : Matrix (Fin n) (Fin n) ℂ := diagonal s
  have hS : S ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change S * S.conjTranspose = 1
    simp only [S, diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq, one_apply_eq]
      by_cases hi : 0 ≤ x i <;> simp [s, hi]
    · simp [hij]
  have hprod : S * diagonal (fun i => (x i : ℂ)) = diagonal (fun i => ((|x i| : ℝ) : ℂ)) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : 0 ≤ x i
    · simp [s, hi, abs_of_nonneg hi]
    · simp [s, hi, abs_of_neg (lt_of_not_ge hi)]
  have h := hN.unitary_invariant ⟨S, hS⟩ 1 (diagonal (fun i => (x i : ℂ)))
  change N (S * diagonal (fun i => (x i : ℂ)) * 1) = _ at h
  rw [mul_one, hprod] at h
  exact h

/-- Permutations on a real diagonal are implemented by permutation unitary conjugation. -/
theorem realDiagonalSeminorm_perm (N : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hN : IsUnitarilyInvariantNorm N) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    realDiagonalSeminorm N hN (x ∘ σ) = realDiagonalSeminorm N hN x := by
  let P : Matrix (Fin n) (Fin n) ℂ := σ.permMatrix ℂ
  have hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change P * P.conjTranspose = 1
    simp only [P, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one]
  have hprod : P * diagonal (fun i => (x i : ℂ)) * star P =
      diagonal (fun i => (x (σ i) : ℂ)) := by
    simp only [P, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
    change σ.toPEquiv.toMatrix * diagonal (fun i => (x i : ℂ)) *
      (σ⁻¹).toPEquiv.toMatrix = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.submatrix_apply, Equiv.Perm.inv_def]
    · simp [Matrix.submatrix_apply, Equiv.Perm.inv_def, hij, σ.injective.ne hij]
  have h := hN.unitary_invariant ⟨P, hP⟩ (star ⟨P, hP⟩)
    (diagonal (fun i => (x i : ℂ)))
  change N (P * diagonal (fun i => (x i : ℂ)) * star P) = _ at h
  rw [hprod] at h
  exact h

/-- All initial singular-value sum bounds imply the norm bound for any supplied UI norm. -/
theorem norm_le_of_singularValues_weakMajorization
    (N : Matrix (Fin n) (Fin n) ℂ → ℝ) (hN : IsUnitarilyInvariantNorm N)
    (M K : Matrix (Fin n) (Fin n) ℂ)
    (hMK : weakMajorization n (singularValues M) (singularValues K)) : N M ≤ N K := by
  rw [norm_eq_singularDiagonal M N hN, norm_eq_singularDiagonal K N hN]
  exact symmetricGauge_mono_weakMajorization (realDiagonalSeminorm N hN)
    (realDiagonalSeminorm_abs N hN) (realDiagonalSeminorm_perm N hN)
    ((singularValues_antitone M).antitoneOn _) (fun i _ => singularValues_nonneg M i) hMK

end Proof
