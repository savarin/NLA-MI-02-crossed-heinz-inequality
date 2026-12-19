/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LogResolvent
public import Proof.SignCayley
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Differentiation of the positive path and its resolvents in MI-02 -/

@[expose] public section

namespace Proof

open Matrix ContinuousLinearMap
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

/-- The positive path in the proof of the logarithmic trace inequality. -/
def logarithmicPath (G R : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp (s • G) * R * NormedSpace.exp (s • G)

/-- Its derivative has precisely the anticommutator form used by the resolvent calculation. -/
theorem logarithmicPath_hasDerivAt (G R : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (logarithmicPath G R)
      (G * logarithmicPath G R s + logarithmicPath G R s * G) s := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) G s
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) G s
  have hh := (h1.mul_const R).mul h2
  change HasDerivAt (fun t : ℝ => NormedSpace.exp (t • G) * R * NormedSpace.exp (t • G)) _ s
  simpa only [logarithmicPath, Pi.mul_def, Matrix.mul_assoc] using hh

/-- Every point of the path remains positive definite, for every real path parameter. -/
theorem logarithmicPath_posDef (G R : Matrix ι ι ℂ) (hG : G.IsHermitian)
    (hR : R.PosDef) (s : ℝ) : (logarithmicPath G R s).PosDef := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  have hsa : IsSelfAdjoint (s • G) := (show IsSelfAdjoint s from rfl).smul (show IsSelfAdjoint G from hG)
  have he : (NormedSpace.exp (s • G)).conjTranspose = NormedSpace.exp (s • G) :=
    (IsSelfAdjoint.of_nonneg hsa.exp_nonneg).star_eq
  have hu : IsUnit (NormedSpace.exp (s • G)) := NormedSpace.isUnit_exp _
  simpa only [he, logarithmicPath] using
    hR.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu)

/-- Fréchet derivative of the nonsingular matrix inverse at an invertible matrix. -/
theorem hasFDerivAt_matrix_inverse (M : Matrix ι ι ℂ) (hM : IsUnit M) :
    HasFDerivAt (fun X : Matrix ι ι ℂ => X⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℂ) M⁻¹ M⁻¹) M := by
  have hu : (hM.unit : Matrix ι ι ℂ) = M := hM.unit_spec
  have hi : (↑hM.unit⁻¹ : Matrix ι ι ℂ) = M⁻¹ := by
    calc
      _ = Ring.inverse (hM.unit : Matrix ι ι ℂ) := (Ring.inverse_unit hM.unit).symm
      _ = Ring.inverse M := congrArg Ring.inverse hu
      _ = _ := (Matrix.nonsing_inv_eq_ringInverse M).symm
  have hh := hasFDerivAt_ringInverse (𝕜 := ℝ) hM.unit
  rw [hu, hi] at hh
  simpa only [show (fun X : Matrix ι ι ℂ => X⁻¹) = Ring.inverse from
    funext (fun X => Matrix.nonsing_inv_eq_ringInverse X)] using hh

/-- Differentiation of a scalar-shifted resolvent of the positive path. -/
theorem logarithmicPath_resolvent_hasDerivAt (G R : Matrix ι ι ℂ)
    (hG : G.IsHermitian) (hR : R.PosDef) (s x : ℝ) (hx : 0 ≤ x) :
    let Q := (logarithmicPath G R s + x • (1 : Matrix ι ι ℂ))⁻¹
    HasDerivAt (fun t : ℝ => (logarithmicPath G R t + x • (1 : Matrix ι ι ℂ))⁻¹)
      (-(Q * (G * logarithmicPath G R s + logarithmicPath G R s * G) * Q)) s := by
  have hM := (posDef_add_nonneg_identity _ (logarithmicPath_posDef G R hG hR s) x hx).isUnit
  have hh := (hasFDerivAt_matrix_inverse _ hM).comp_hasDerivAt s
    ((logarithmicPath_hasDerivAt G R s).add_const (x • (1 : Matrix ι ι ℂ)))
  simpa only [Function.comp_def, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply] using hh

/-- The logarithmic-integral integrand has the positive derivative used in the paper. -/
theorem logarithmic_integrand_hasDerivAt (G R : Matrix ι ι ℂ)
    (hG : G.IsHermitian) (hR : R.PosDef) (s x : ℝ) (hx : 0 ≤ x) :
    let Q := (logarithmicPath G R s + x • (1 : Matrix ι ι ℂ))⁻¹
    HasDerivAt (fun t : ℝ => (1 + x)⁻¹ • (1 : Matrix ι ι ℂ) -
      (logarithmicPath G R t + x • (1 : Matrix ι ι ℂ))⁻¹)
      (Q * (G * logarithmicPath G R s + logarithmicPath G R s * G) * Q) s := by
  simpa only [neg_neg] using
    (logarithmicPath_resolvent_hasDerivAt G R hG hR s x hx).const_sub
      ((1 + x)⁻¹ • (1 : Matrix ι ι ℂ))

end
end Proof
