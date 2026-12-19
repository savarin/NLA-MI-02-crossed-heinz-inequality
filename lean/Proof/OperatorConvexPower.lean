/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralIntegral
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.RingInverseOrder

/-!
# Operator convexity of `x^p` for `1 < p < 2`

Paper lines 140–144: `x^2/(u+x) = x - u + u^2/(u+x)` is operator convex by inverse convexity,
and integration gives `C^p ≤ (P^p + Q^p)/2` for the midpoint `C = (P+Q)/2`. The integral
representation is Mathlib's `rpowIntegrand₁₂`, whose integrand is `u^(p-2) x^2/(u+x)`.
The comparison is proved for every quadratic form, which is what the singular values need.
-/

@[expose] public section

namespace Proof

open Matrix Set MeasureTheory
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : ℕ}

/-- For `t > 0` the integrand of `x^p` is a linear function plus a shifted inverse. -/
theorem cfc_rpowIntegrand₁₂ (p : ℝ) {t : ℝ} (ht : 0 < t) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.PosSemidef) :
    cfc (Real.rpowIntegrand₁₂ p t) X =
      (t ^ (p - 1) * t⁻¹) • X + ((t ^ (p - 1) * t) • Ring.inverse (algebraMap ℝ _ t + X) -
        algebraMap ℝ _ (t ^ (p - 1))) := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ X) := continuousOn_matrix_spectrum X hX.1 f
  have hspec : ∀ x ∈ spectrum ℝ X, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hX.nonneg hx
  have hinv : cfc (fun x : ℝ => (t + x)⁻¹) X = Ring.inverse (algebraMap ℝ _ t + X) := by
    rw [cfc_inv (fun x : ℝ => t + x) X (fun x hx => (by linarith [hspec x hx] : 0 < t + x).ne')
      (hc _), cfc_const_add t (fun x : ℝ => x) X (hc _), cfc_id' (p := IsSelfAdjoint) ℝ X hX.1]
  have hfun : (spectrum ℝ X).EqOn (Real.rpowIntegrand₁₂ p t) (fun x => (t ^ (p - 1) * t⁻¹) * x +
      ((t ^ (p - 1) * t) * (t + x)⁻¹ - t ^ (p - 1))) := by
    intro x _
    simp only [Real.rpowIntegrand₁₂]
    ring
  rw [cfc_congr hfun, cfc_add (a := X) (fun x => (t ^ (p - 1) * t⁻¹) * x)
      (fun x => (t ^ (p - 1) * t) * (t + x)⁻¹ - t ^ (p - 1)) (hc _) (hc _),
    cfc_const_mul_id (p := IsSelfAdjoint) (t ^ (p - 1) * t⁻¹) X hX.1,
    cfc_sub (a := X) (f := fun x => (t ^ (p - 1) * t) * (t + x)⁻¹)
      (g := fun _ => t ^ (p - 1)) (hf := hc _) (hg := hc _),
    cfc_const_mul _ _ X (hc _), hinv, cfc_const (p := IsSelfAdjoint) _ X hX.1]

theorem midpoint_posSemidef {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) : ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q).PosSemidef :=
  (hP.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (hQ.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))

/-- Midpoint convexity of each integrand, tested on a quadratic form. -/
theorem quadraticForm_rpowIntegrand₁₂_midpoint_le (p : ℝ) {t : ℝ} (ht : 0 < t)
    (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (x : EuclideanSpace ℂ (Fin n)) :
    quadraticForm x (cfc (Real.rpowIntegrand₁₂ p t) ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q)) ≤
      1 / 2 * quadraticForm x (cfc (Real.rpowIntegrand₁₂ p t) P) +
        1 / 2 * quadraticForm x (cfc (Real.rpowIntegrand₁₂ p t) Q) := by
  have hconv := (CStarAlgebra.convexOn_ringInverse_algebraMap_add
    (A := Matrix (Fin n) (Fin n) ℂ) ht).2 (show P ∈ Ici 0 from hP.nonneg)
    (show Q ∈ Ici 0 from hQ.nonneg) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hq := quadraticForm_mono hconv x
  rw [cfc_rpowIntegrand₁₂ p ht _ (midpoint_posSemidef hP hQ), cfc_rpowIntegrand₁₂ p ht P hP,
    cfc_rpowIntegrand₁₂ p ht Q hQ]
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hq ⊢
  have hβ : 0 ≤ t ^ (p - 1) * t := mul_nonneg (Real.rpow_nonneg ht.le _) ht.le
  nlinarith [mul_le_mul_of_nonneg_left hq hβ]

/-- A quadratic form of `X^p` is the integral of the quadratic forms of the integrands. -/
theorem quadraticForm_rpow_eq_integral {p : ℝ} {μ : Measure ℝ}
    (hμ : ∀ y ∈ Ici (0 : ℝ), IntegrableOn (fun t => Real.rpowIntegrand₁₂ p t y) (Ioi 0) μ ∧
      y ^ p = ∫ t in Ioi 0, Real.rpowIntegrand₁₂ p t y ∂μ)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) (x : EuclideanSpace ℂ (Fin n)) :
    IntegrableOn (fun t => quadraticForm x (cfc (Real.rpowIntegrand₁₂ p t) X)) (Ioi 0) μ ∧
      quadraticForm x (cfc (fun y : ℝ => y ^ p) X) =
        ∫ t in Ioi 0, quadraticForm x (cfc (Real.rpowIntegrand₁₂ p t) X) ∂μ := by
  obtain ⟨hi, he⟩ := integral_linear_cfc (quadraticForm x) X hX.1 μ (Ioi 0)
    (fun t y => Real.rpowIntegrand₁₂ p t y) (fun j => (hμ _ (hX.eigenvalues_nonneg j)).1)
  refine ⟨hi, ?_⟩
  have h2 : cfc (fun y : ℝ => y ^ p) X =
      cfc (fun y => ∫ t in Ioi 0, Real.rpowIntegrand₁₂ p t y ∂μ) X :=
    cfc_congr (fun y hy => (hμ y (spectrum_nonneg_of_nonneg hX.nonneg hy)).2)
  rw [h2]
  exact he.symm

/-- Operator convexity of `x^p` at the midpoint, for every quadratic form. -/
theorem quadraticForm_rpow_midpoint_le {p : ℝ} (hp : p ∈ Ioo 1 2)
    (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (x : EuclideanSpace ℂ (Fin n)) :
    quadraticForm x (cfc (fun y : ℝ => y ^ p) ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q)) ≤
      1 / 2 * quadraticForm x (cfc (fun y : ℝ => y ^ p) P) +
        1 / 2 * quadraticForm x (cfc (fun y : ℝ => y ^ p) Q) := by
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₁₂ hp
  obtain ⟨hiC, heC⟩ := quadraticForm_rpow_eq_integral hμ _ (midpoint_posSemidef hP hQ) x
  obtain ⟨hiP, heP⟩ := quadraticForm_rpow_eq_integral hμ P hP x
  obtain ⟨hiQ, heQ⟩ := quadraticForm_rpow_eq_integral hμ Q hQ x
  have hiP' := Integrable.const_mul hiP (1 / 2)
  have hiQ' := Integrable.const_mul hiQ (1 / 2)
  rw [heC, heP, heQ, ← integral_const_mul, ← integral_const_mul, ← integral_add hiP' hiQ']
  exact setIntegral_mono_on hiC (hiP'.add hiQ') measurableSet_Ioi
    (fun t ht => quadraticForm_rpowIntegrand₁₂_midpoint_le p ht P Q hP hQ x)

/-- The singular values of `C^p` lie below those of `(P^p + Q^p)/2`. -/
theorem singularValues_rpow_midpoint_le {p : ℝ} (hp : p ∈ Ioo 1 2)
    (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (i : ℕ) :
    singularValues (cfc (fun y : ℝ => y ^ p) ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q)) i ≤
      singularValues ((1 / 2 : ℝ) • cfc (fun y : ℝ => y ^ p) P +
        (1 / 2 : ℝ) • cfc (fun y : ℝ => y ^ p) Q) i := by
  have hpow {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) :
      (cfc (fun y : ℝ => y ^ p) X).PosSemidef :=
    (cfc_nonneg (fun y hy =>
      Real.rpow_nonneg (spectrum_nonneg_of_nonneg hX.nonneg hy) p)).posSemidef
  apply singularValues_mono_of_quadraticForm (hpow (midpoint_posSemidef hP hQ))
    (((hpow hP).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
      ((hpow hQ).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)))
  intro x
  simp only [map_add, map_smul, smul_eq_mul]
  exact quadraticForm_rpow_midpoint_le hp P Q hP hQ x

end Proof
