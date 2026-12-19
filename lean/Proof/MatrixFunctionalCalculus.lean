/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-! # Diagonal and unitary covariance of the real matrix functional calculus -/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex coordinate vectors embedded as diagonal matrices. -/
def diagonalComplexStarAlgHom : (ι → ℂ) →⋆ₐ[ℂ] Matrix ι ι ℂ :=
  { Matrix.diagonalAlgHom (n := ι) (α := ℂ) ℂ with
    map_star' d := by simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose] }

/-- Apply a continuous real function entrywise on a real diagonal. -/
theorem cfc_real_diagonal (f : ℝ → ℝ) (hf : Continuous f) (d : ι → ℝ) :
    cfc f (diagonal (fun i => (d i : ℂ))) = diagonal (fun i => (f (d i) : ℂ)) := by
  let : ContinuousFunctionalCalculus ℝ (ι → ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let φ := diagonalComplexStarAlgHom (ι := ι)
  let z : ι → ℂ := fun i => (d i : ℂ)
  have hφ : Continuous φ := by
    change Continuous (fun d : ι → ℂ => diagonal d)
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases h : i = j
    · subst j
      simp only [diagonal_apply_eq]
      fun_prop
    · simp only [diagonal_apply_ne _ h]
      exact continuous_const
  have hd : IsSelfAdjoint z := by ext i; simp [z]
  have hφd : IsSelfAdjoint (φ z) := by
    change (diagonal z).conjTranspose = diagonal z
    simp [diagonal_conjTranspose, z, Pi.star_def]
  have hpi : cfc f z = fun i => (f (d i) : ℂ) := by
    rw [cfc_map_pi (R := ℝ) (S := ℂ) f z hf.continuousOn hd
      (fun i => by change star (d i : ℂ) = (d i : ℂ); simp)]
    ext i
    exact cfc_algebraMap (A := ℂ) (d i) f
  have hh := StarAlgHomClass.map_cfc (R := ℝ) (S := ℂ) φ f z hf.continuousOn hφ hd hφd
  rw [hpi] at hh
  exact hh.symm

/-- Unitary conjugation commutes with every continuous real scalar function. -/
theorem cfc_unitary_conjugate (U : unitary (Matrix ι ι ℂ)) (D : Matrix ι ι ℂ)
    (hD : D.IsHermitian) (f : ℝ → ℝ) (hf : Continuous f) :
    cfc f ((U : Matrix ι ι ℂ) * D * star (U : Matrix ι ι ℂ)) =
      (U : Matrix ι ι ℂ) * cfc f D * star (U : Matrix ι ι ℂ) := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hs : IsSelfAdjoint (φ D) := by
    change star (φ D) = φ D
    rw [← map_star]
    exact congrArg φ hD.eq
  have hh := StarAlgHomClass.map_cfc (R := ℝ) (S := ℂ) φ f D hf.continuousOn
    (by
      change Continuous (fun X : Matrix ι ι ℂ =>
        (U : Matrix ι ι ℂ) * X * star (U : Matrix ι ι ℂ))
      fun_prop) hD hs
  exact hh.symm

/-- Real powers of a nonnegative real diagonal are computed entrywise. -/
theorem rpow_real_diagonal (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (p : ℝ) (hp : 0 ≤ p) :
    CFC.rpow (diagonal (fun i => (d i : ℂ))) p =
      diagonal (fun i => ((d i ^ p : ℝ) : ℂ)) := by
  have hpos : (diagonal (fun i => (d i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hd i))
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hpos.nonneg]
  exact cfc_real_diagonal _ (Real.continuous_rpow_const hp) d

/-- Nonnegative real powers commute with unitary conjugation of a positive matrix. -/
theorem rpow_unitary_conjugate (U : unitary (Matrix ι ι ℂ))
    (D : Matrix ι ι ℂ) (hD : D.PosSemidef) (p : ℝ) (hp : 0 ≤ p) :
    CFC.rpow ((U : Matrix ι ι ℂ) * D * star (U : Matrix ι ι ℂ)) p =
      (U : Matrix ι ι ℂ) * CFC.rpow D p * star (U : Matrix ι ι ℂ) := by
  have hpos : ((U : Matrix ι ι ℂ) * D * star (U : Matrix ι ι ℂ)).PosSemidef :=
    hD.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)
  simp only [CFC.rpow_eq_pow]
  rw [CFC.rpow_eq_cfc_real hpos.nonneg, CFC.rpow_eq_cfc_real hD.nonneg]
  exact cfc_unitary_conjugate U D hD.isHermitian _ (Real.continuous_rpow_const hp)

/-- Spectral real powers are homogeneous under nonnegative real scaling. -/
theorem rpow_real_smul (D : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (c p : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p) :
    CFC.rpow (c • D) p = c ^ p • CFC.rpow D p := by
  have hsa : IsSelfAdjoint D := hD.isHermitian
  have hscaled : 0 ≤ c • D := smul_nonneg hc hD.nonneg
  simp only [CFC.rpow_eq_pow]
  rw [CFC.rpow_eq_cfc_real hscaled, CFC.rpow_eq_cfc_real hD.nonneg,
    ← cfc_const_mul (c ^ p) (fun x : ℝ => x ^ p) D
      (Real.continuous_rpow_const hp).continuousOn,
    ← cfc_const_mul_id (p := IsSelfAdjoint) c D hsa,
    ← cfc_comp' (p := IsSelfAdjoint) (fun x : ℝ => x ^ p) (fun x : ℝ => c * x) D
      (Real.continuous_rpow_const hp).continuousOn (by fun_prop) hsa]
  apply cfc_congr
  intro x hx
  exact Real.mul_rpow hc (spectrum_nonneg_of_nonneg hD.nonneg hx)

end Proof
