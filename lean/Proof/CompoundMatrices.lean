/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algebraic complex exterior powers for MI-02's trace comparison

The matrix representation below preserves identity and multiplication over `ℂ`. Its adjoint,
positivity, spectral-power, and operator-norm properties remain to be proved. In particular this
file does not yet provide the exterior-power trace inequality of paper lines 87–114.
-/

@[expose] public section

namespace Proof

noncomputable section

/-- The standard wedge basis of the complex coordinate space. -/
def compoundBasis (n k : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) k) ℂ (⋀[ℂ]^k (Fin n → ℂ)) :=
  (Pi.basisFun ℂ (Fin n)).exteriorPower k

/-- The matrix of the induced exterior-power map in the standard wedge basis. -/
def compoundMatrix {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℂ :=
  LinearMap.toMatrix (compoundBasis n k) (compoundBasis n k)
    (exteriorPower.map k (Matrix.toLin' M))

/-- Exterior powers preserve the identity, also when the wedge dimension is zero. -/
theorem compoundMatrix_one (n k : ℕ) : compoundMatrix k (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp only [compoundMatrix, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

/-- Exterior powers preserve multiplication in the matrix representation. -/
theorem compoundMatrix_mul {n : ℕ} (k : ℕ) (M N : Matrix (Fin n) (Fin n) ℂ) :
    compoundMatrix k (M * N) = compoundMatrix k M * compoundMatrix k N := by
  simp only [compoundMatrix, Matrix.toLin'_mul, exteriorPower.map_comp]
  exact LinearMap.toMatrix_comp _ _ _ _ _

/-- The algebraic exterior-power representation preserves all natural powers. -/
theorem compoundMatrix_pow {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) :
    compoundMatrix k (M ^ r) = compoundMatrix k M ^ r := by
  induction r with
  | zero => simp only [pow_zero, compoundMatrix_one]
  | succ r ih => rw [pow_succ, compoundMatrix_mul, ih, pow_succ]

/-- It preserves nonsingular inverses for invertible input matrices. -/
theorem compoundMatrix_inverse {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsUnit M) : compoundMatrix k M⁻¹ = (compoundMatrix k M)⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_right_inv
  rw [← compoundMatrix_mul,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM), compoundMatrix_one]

/-- The compound entries are the minors in the increasing subset orders. -/
theorem compoundMatrix_apply {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (s t : Set.powersetCard (Fin n) k) :
    compoundMatrix k M s t =
      (M.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
        (Set.powersetCard.ofFinEmbEquiv.symm t)).det := by
  simp only [compoundMatrix, LinearMap.toMatrix_apply, compoundBasis,
    exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply]
  rw [exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.transpose_apply, Matrix.submatrix_apply, Module.Basis.coord_apply,
    Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single]

/-- The complex compound representation preserves adjoints. -/
theorem compoundMatrix_conjTranspose {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    compoundMatrix k M.conjTranspose = (compoundMatrix k M).conjTranspose := by
  ext s t
  rw [compoundMatrix_apply, Matrix.conjTranspose_apply, compoundMatrix_apply,
    ← Matrix.det_conjTranspose]
  congr 1

/-- A unitary remains unitary under every complex exterior power. -/
theorem compoundMatrix_mem_unitary {n : ℕ} (k : ℕ)
    (U : unitary (Matrix (Fin n) (Fin n) ℂ)) :
    compoundMatrix k (U : Matrix (Fin n) (Fin n) ℂ) ∈
      unitary (Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℂ) := by
  rw [Unitary.mem_iff]
  simp only [Matrix.star_eq_conjTranspose]
  have h₁ : (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose * U = 1 :=
    Unitary.coe_star_mul_self U
  have h₂ : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose = 1 :=
    Unitary.coe_mul_star_self U
  constructor
  · rw [← compoundMatrix_conjTranspose, ← compoundMatrix_mul, h₁, compoundMatrix_one]
  · rw [← compoundMatrix_conjTranspose, ← compoundMatrix_mul, h₂, compoundMatrix_one]

/-- The compound of a diagonal has all subset products on its diagonal. -/
theorem compoundMatrix_diagonal {n : ℕ} (k : ℕ) (d : Fin n → ℂ) :
    compoundMatrix k (Matrix.diagonal d) = Matrix.diagonal
      (fun s : Set.powersetCard (Fin n) k =>
        ∏ i : Fin k, d (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
  classical
  ext s t
  rw [compoundMatrix_apply]
  by_cases hst : s = t
  · subst t
    rw [Matrix.submatrix_diagonal d _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective,
      Matrix.det_diagonal, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hst]
    obtain ⟨x, hxs, hxt⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s t).mp hst
    obtain ⟨i, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hxs
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    apply Matrix.diagonal_apply_ne
    intro hij
    apply hxt
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨j, hij.symm⟩

end
end Proof
