/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MatrixFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # The sandwich-power norm comparison in MI-02, paper lines 93–109 -/

@[expose] public section

namespace Proof

open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The core order implication behind the sandwich-power norm comparison. -/
theorem sandwich_power_le_one_imp (D E : Matrix ι ι ℂ)
    (hD : D.PosDef) (hE : E.PosDef) (p : ℝ) (hp : 1 ≤ p)
    (h : CFC.rpow D (p / 2) * CFC.rpow E p * CFC.rpow D (p / 2) ≤ 1) :
    CFC.sqrt D * E * CFC.sqrt D ≤ 1 := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let T := CFC.rpow D (p / 2)
  let J := CFC.rpow D (-(p / 2))
  have hJT : J * T = 1 := by
    simpa only [J, T, CFC.rpow_eq_pow] using
      CFC.rpow_neg_mul_rpow (p / 2) hD.isStrictlyPositive
  have hTJ : T * J = 1 := by
    simpa only [J, T, CFC.rpow_eq_pow] using
      CFC.rpow_mul_rpow_neg (p / 2) hD.isStrictlyPositive
  have hJJ : J * J = CFC.rpow D (-p) := by
    simp only [J, CFC.rpow_eq_pow]
    rw [← CFC.rpow_add hD.isUnit]
    congr 1
    ring
  have he : CFC.rpow E p ≤ CFC.rpow D (-p) := by
    have hc := conjugate_le_conjugate_of_nonneg h (CFC.rpow_nonneg (a := D) (y := -(p / 2)))
    change J * (T * CFC.rpow E p * T) * J ≤ J * 1 * J at hc
    have heq : J * (T * CFC.rpow E p * T) * J = CFC.rpow E p := by
      calc
        _ = (J * T) * CFC.rpow E p * (T * J) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJT, hTJ, Matrix.one_mul, Matrix.mul_one]
    simpa only [heq, Matrix.mul_one, hJJ] using hc
  have hexp : p⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hp0.le, inv_le_one_of_one_le₀ hp⟩
  have heroot := CFC.rpow_le_rpow hexp he
  have hleft : CFC.rpow (CFC.rpow E p) p⁻¹ = E := by
    simpa only [CFC.rpow_eq_pow] using CFC.rpow_rpow_inv E p hp0.ne' hE.isStrictlyPositive
  have hright : CFC.rpow (CFC.rpow D (-p)) p⁻¹ = CFC.rpow D (-1) := by
    simp only [CFC.rpow_eq_pow]
    rw [CFC.rpow_rpow D (-p) p⁻¹ hD.isStrictlyPositive]
    congr 1
    field_simp
  change CFC.rpow (CFC.rpow E p) p⁻¹ ≤ CFC.rpow (CFC.rpow D (-p)) p⁻¹ at heroot
  rw [hleft, hright] at heroot
  have hc := conjugate_le_conjugate_of_nonneg heroot (CFC.sqrt_nonneg D)
  have hnorm : CFC.sqrt D * CFC.rpow D (-1) * CFC.sqrt D = 1 := by
    simp only [CFC.sqrt_eq_rpow, CFC.rpow_eq_pow]
    rw [← CFC.rpow_add hD.isUnit, ← CFC.rpow_add hD.isUnit]
    norm_num
    exact CFC.rpow_zero D hD.posSemidef.nonneg
  exact hc.trans_eq hnorm

/-- Scaling the identity-threshold implication gives a scalar-threshold implication. -/
theorem sandwich_power_le_scalar_imp (D E : Matrix ι ι ℂ)
    (hD : D.PosDef) (hE : E.PosDef) (p : ℝ) (hp : 1 ≤ p) (c : ℝ) (hc : 0 < c)
    (h : CFC.rpow D (p / 2) * CFC.rpow E p * CFC.rpow D (p / 2) ≤ c ^ p • 1) :
    CFC.sqrt D * E * CFC.sqrt D ≤ c • 1 := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hEp : (c⁻¹ • E).PosDef := hE.smul (inv_pos.mpr hc)
  have hrpow : (c⁻¹) ^ p * c ^ p = 1 := by
    rw [Real.inv_rpow hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc p).ne']
  have hscaled : CFC.rpow D (p / 2) * CFC.rpow (c⁻¹ • E) p *
      CFC.rpow D (p / 2) ≤ 1 := by
    rw [rpow_real_smul E hE.posSemidef c⁻¹ p (inv_nonneg.mpr hc.le) hp0,
      Matrix.mul_smul, Matrix.smul_mul]
    have hs := smul_le_smul_of_nonneg_left h (Real.rpow_nonneg (inv_nonneg.mpr hc.le) p)
    simpa only [smul_smul, hrpow, one_smul] using hs
  have hsmall := sandwich_power_le_one_imp D (c⁻¹ • E) hD hEp p hp hscaled
  rw [Matrix.mul_smul, Matrix.smul_mul] at hsmall
  have hs := smul_le_smul_of_nonneg_left hsmall hc.le
  simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using hs

/-- The operator-norm sandwich-power comparison, for every real exponent `p ≥ 1`. -/
theorem norm_sandwich_rpow_le (D E : Matrix ι ι ℂ)
    (hD : D.PosDef) (hE : E.PosDef) (p : ℝ) (hp : 1 ≤ p) :
    ‖CFC.sqrt D * E * CFC.sqrt D‖ ^ p ≤
      ‖CFC.rpow D (p / 2) * CFC.rpow E p * CFC.rpow D (p / 2)‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases htriv : Subsingleton (Matrix ι ι ℂ)
  · let := htriv
    simp only [Subsingleton.elim (CFC.sqrt D * E * CFC.sqrt D) 0, norm_zero,
      Real.zero_rpow hp0.ne']
    exact norm_nonneg _
  let : Nontrivial (Matrix ι ι ℂ) := not_subsingleton_iff_nontrivial.mp htriv
  let T := CFC.rpow D (p / 2)
  let Y := T * CFC.rpow E p * T
  let X := CFC.sqrt D * E * CFC.sqrt D
  have hTunit : IsUnit T := by
    simpa only [T, CFC.rpow_eq_pow] using hD.isUnit.cfcRpow (p / 2) hD.posSemidef.nonneg
  have hEpunit : IsUnit (CFC.rpow E p) := by
    simpa only [CFC.rpow_eq_pow] using hE.isUnit.cfcRpow p hE.posSemidef.nonneg
  have hYunit : IsUnit Y := (hTunit.mul hEpunit).mul hTunit
  have hYn : 0 < ‖Y‖ := norm_pos_iff.mpr hYunit.ne_zero
  have hTsa : T.conjTranspose = T := (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg).star_eq
  have hYpos : Y.PosSemidef := by
    have hEp : (CFC.rpow E p).PosSemidef :=
      (show (0 : Matrix ι ι ℂ) ≤ CFC.rpow E p from CFC.rpow_nonneg).posSemidef
    simpa only [hTsa] using hEp.mul_mul_conjTranspose_same T
  have hSsa : (CFC.sqrt D).conjTranspose = CFC.sqrt D :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)).star_eq
  have hXpos : X.PosSemidef := by
    simpa only [hSsa] using hE.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt D)
  let c := ‖Y‖ ^ p⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos hYn _
  have hcp : c ^ p = ‖Y‖ := by
    dsimp only [c]
    rw [← Real.rpow_mul hYn.le, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hYbound : Y ≤ c ^ p • (1 : Matrix ι ι ℂ) := by
    rw [hcp, ← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap Y hYn.le hYpos.nonneg).mp le_rfl
  have hXbound : X ≤ c • (1 : Matrix ι ι ℂ) :=
    sandwich_power_le_scalar_imp D E hD hE p hp c hc hYbound
  have hnorm : ‖X‖ ≤ c := by
    rw [← Algebra.algebraMap_eq_smul_one] at hXbound
    exact (CStarAlgebra.norm_le_iff_le_algebraMap X hc.le hXpos.nonneg).mpr hXbound
  exact (Real.rpow_le_rpow (norm_nonneg X) hnorm hp0.le).trans_eq hcp

end Proof
