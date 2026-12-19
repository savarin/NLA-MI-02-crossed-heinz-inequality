/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.DoubledDilation
public import Proof.OperatorConvexPower

/-!
# Reduction to the rational inequality

Paper lines 125–145. For `0 < t < 1/2` put `q = 1 - t`, `r = t/q`, `P = A^q`, `Q = B^q`, so
that the crossed matrix is `P^r Q + Q^r P` and `P^(1+r) = A`. Rescaling (rat) by `u` bounds
each integrand `u^r (f(P/u) Q/u + f(Q/u) P/u)` by `2 c g_u(c)` on the singular values `c` of
`C = (P+Q)/2`, and integrating against Mathlib's measure for `x^r` gives
`s(P^r Q + Q^r P) ≺_w 2 s(C)^(1+r)`. Operator convexity then gives `C^(1+r) ≤ (A+B)/2`.
Each Ky Fan sum is attained by a real linear functional, so only scalar integrals appear.
-/

@[expose] public section

namespace Proof

open Matrix Set MeasureTheory
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : ℕ}

theorem half_smul_eq (M : Matrix (Fin n) (Fin n) ℂ) : (1 / 2 : ℂ) • M = (1 / 2 : ℝ) • M := by
  rw [← Complex.coe_smul]
  norm_num

theorem kyFan_real_smul {a : ℝ} (ha : 0 ≤ a) (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    kyFan (a • M) k = a * kyFan M k := by
  rw [← Complex.coe_smul, kyFan_smul, Complex.norm_real, Real.norm_of_nonneg ha]

/-- A spectral function of a real multiple. -/
theorem cfc_comp_const_mul (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) (a : ℝ)
    (f : ℝ → ℝ) : cfc (fun x => f (a * x)) X = cfc f (a • X) := by
  rw [← cfc_comp_finite hX (fun x => a * x) f, cfc_const_mul_id (p := IsSelfAdjoint) a X hX]

/-- The integrand of `x^r` (`0 < r < 1`) is a rescaled `f(x) = x/(1+x)`. -/
theorem cfc_rpowIntegrand₀₁ (r : ℝ) {t : ℝ} (ht : 0 < t) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.PosSemidef) :
    cfc (Real.rpowIntegrand₀₁ r t) X = (t ^ r * t⁻¹) • matrixF (t⁻¹ • X) := by
  have hX' : (t⁻¹ • X).PosSemidef := hX.smul (inv_nonneg.mpr ht.le)
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ X) := continuousOn_matrix_spectrum X hX.1 f
  rw [← cfc_rationalF _ hX', ← cfc_comp_const_mul X hX.1, ← cfc_const_mul _ _ X (hc _)]
  apply cfc_congr
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hX.nonneg hx
  have htx : 0 < t + x := by linarith
  simp only [Real.rpowIntegrand₀₁, rationalF]
  field_simp
  ring

/-- The bound (rat) rescaled by `u = t`, for one integrand. -/
theorem integrand_kyFan_le (r : ℝ) {t : ℝ} (ht : 0 < t) (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {k : ℕ} (hk : k ≤ n) :
    kyFan (cfc (Real.rpowIntegrand₀₁ r t) P * Q + cfc (Real.rpowIntegrand₀₁ r t) Q * P) k ≤
      2 * ∑ i ∈ Finset.range k, singularValues ((1 / 2 : ℂ) • (P + Q)) i *
        Real.rpowIntegrand₀₁ r t (singularValues ((1 / 2 : ℂ) • (P + Q)) i) := by
  set P' := t⁻¹ • P with hP'def
  set Q' := t⁻¹ • Q with hQ'def
  have hP' : P'.PosSemidef := hP.smul (inv_nonneg.mpr ht.le)
  have hQ' : Q'.PosSemidef := hQ.smul (inv_nonneg.mpr ht.le)
  set C := (1 / 2 : ℂ) • (P + Q) with hCdef
  have hC : C.PosSemidef := by
    rw [hCdef, half_smul_eq]
    exact (hP.add hQ).smul (by norm_num)
  set X := P' * (1 + P')⁻¹ * Q' + Q' * (1 + Q')⁻¹ * P' with hXdef
  have htr : 0 ≤ t ^ r := Real.rpow_nonneg ht.le r
  -- The integrand is `t^r` times the rescaled crossed matrix.
  have hid : cfc (Real.rpowIntegrand₀₁ r t) P * Q + cfc (Real.rpowIntegrand₀₁ r t) Q * P =
      t ^ r • X := by
    rw [cfc_rpowIntegrand₀₁ r ht P hP, cfc_rpowIntegrand₀₁ r ht Q hQ, hXdef, matrixF, matrixF,
      hP'def, hQ'def]
    have hP1 : P = t • (t⁻¹ • P) := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have hQ1 : Q = t • (t⁻¹ • Q) := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    conv_lhs => rw [hQ1]; arg 2; rw [hP1]
    simp only [smul_mul_assoc, Matrix.mul_smul, smul_add, smul_smul]
    congr 2 <;> field_simp
  -- The rescaled midpoint.
  have hC' : (1 / 2 : ℂ) • (P' + Q') = t⁻¹ • C := by
    rw [hP'def, hQ'def, hCdef, ← smul_add, smul_comm]
  have hrat := crossed_rational_kyFan_le P' Q' hP' hQ' k
  rw [hC', ← cfc_rationalD _ (hC.smul (inv_nonneg.mpr ht.le)),
    ← cfc_comp_const_mul C hC.1] at hrat
  -- Singular values of `d(C/t)`.
  have hmono : MonotoneOn (fun x => rationalD (t⁻¹ * x)) (Ici 0) := by
    intro x hx y hy hxy
    exact rationalD_monotoneOn (mul_nonneg (inv_nonneg.mpr ht.le) hx)
      (mul_nonneg (inv_nonneg.mpr ht.le) hy) (mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr ht.le))
  have hsv : ∀ i ∈ Finset.range k, singularValues (cfc (fun x => rationalD (t⁻¹ * x)) C) i =
      rationalD (t⁻¹ * singularValues C i) := by
    intro i hi
    exact singularValues_cfc_of_monotoneOn hC hmono
      (fun x hx => rationalD_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) hx))
      (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
  have hD : kyFan (cfc (fun x => rationalD (t⁻¹ * x)) C) k =
      ∑ i ∈ Finset.range k, rationalD (t⁻¹ * singularValues C i) :=
    Finset.sum_congr rfl hsv
  have hhalf : kyFan ((1 / 2 : ℂ) • X) k = 1 / 2 * kyFan X k := by
    rw [kyFan_smul]
    norm_num
  rw [hid, kyFan_real_smul htr]
  calc t ^ r * kyFan X k = 2 * t ^ r * kyFan ((1 / 2 : ℂ) • X) k := by rw [hhalf]; ring
    _ ≤ 2 * t ^ r * ∑ i ∈ Finset.range k, rationalD (t⁻¹ * singularValues C i) := by
        rw [← hD]
        exact mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = 2 * ∑ i ∈ Finset.range k, singularValues C i *
          Real.rpowIntegrand₀₁ r t (singularValues C i) := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hc0 : 0 ≤ singularValues C i := singularValues_nonneg C i
        have htc : 0 < t + singularValues C i := by linarith
        simp only [Real.rpowIntegrand₀₁, rationalD]
        field_simp
        ring

/-- A real linear functional of `X^r` is the integral over the integrands. -/
theorem linear_rpow_eq_integral {r : ℝ} {μ : Measure ℝ}
    (hμ : ∀ y ∈ Ici (0 : ℝ), IntegrableOn (fun t => Real.rpowIntegrand₀₁ r t y) (Ioi 0) μ ∧
      y ^ r = ∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t y ∂μ)
    (ℓ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) :
    IntegrableOn (fun t => ℓ (cfc (Real.rpowIntegrand₀₁ r t) X)) (Ioi 0) μ ∧
      ℓ (cfc (fun y : ℝ => y ^ r) X) = ∫ t in Ioi 0, ℓ (cfc (Real.rpowIntegrand₀₁ r t) X) ∂μ := by
  obtain ⟨hi, he⟩ := integral_linear_cfc ℓ X hX.1 μ (Ioi 0)
    (fun t y => Real.rpowIntegrand₀₁ r t y) (fun j => (hμ _ (hX.eigenvalues_nonneg j)).1)
  refine ⟨hi, ?_⟩
  have h2 : cfc (fun y : ℝ => y ^ r) X =
      cfc (fun y => ∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t y ∂μ) X :=
    cfc_congr (fun y hy => (hμ y (spectrum_nonneg_of_nonneg hX.nonneg hy)).2)
  rw [h2]
  exact he.symm

/-- The first comparison of (main): `s(P^r Q + Q^r P) ≺_w 2 s(C)^(1+r)`. -/
theorem crossed_rpow_kyFan_le {r : ℝ} (hr : r ∈ Ioo 0 1) (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {k : ℕ} (hk : k ≤ n) :
    kyFan (cfc (fun y : ℝ => y ^ r) P * Q + cfc (fun y : ℝ => y ^ r) Q * P) k ≤
      2 * ∑ i ∈ Finset.range k, singularValues ((1 / 2 : ℂ) • (P + Q)) i ^ (1 + r) := by
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hr
  set c := singularValues ((1 / 2 : ℂ) • (P + Q)) with hcdef
  obtain ⟨ℓ, hℓM, hℓle⟩ := exists_kyFan_functional
    (cfc (fun y : ℝ => y ^ r) P * Q + cfc (fun y : ℝ => y ^ r) Q * P) hk
  set ℓP := ℓ.comp (LinearMap.mulRight ℝ Q) with hℓP
  set ℓQ := ℓ.comp (LinearMap.mulRight ℝ P) with hℓQ
  obtain ⟨hiP, heP⟩ := linear_rpow_eq_integral hμ ℓP P hP
  obtain ⟨hiQ, heQ⟩ := linear_rpow_eq_integral hμ ℓQ Q hQ
  have hsplit (F G : Matrix (Fin n) (Fin n) ℂ) : ℓ (F * Q + G * P) = ℓP F + ℓQ G := by
    simp only [hℓP, hℓQ, LinearMap.comp_apply, LinearMap.mulRight_apply, map_add]
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ℓP (cfc (Real.rpowIntegrand₀₁ r t) P) +
      ℓQ (cfc (Real.rpowIntegrand₀₁ r t) Q) ≤
        2 * ∑ i ∈ Finset.range k, c i * Real.rpowIntegrand₀₁ r t (c i) := by
    intro t ht
    rw [← hsplit]
    exact (hℓle _).trans (integrand_kyFan_le r ht P Q hP hQ hk)
  have hint_c (i : ℕ) : IntegrableOn (fun t => c i * Real.rpowIntegrand₀₁ r t (c i)) (Ioi 0) μ :=
    Integrable.const_mul (hμ _ (singularValues_nonneg _ i)).1 (c i)
  have hiR : IntegrableOn (fun t => 2 * ∑ i ∈ Finset.range k,
      c i * Real.rpowIntegrand₀₁ r t (c i)) (Ioi 0) μ :=
    Integrable.const_mul (integrable_finsetSum _ (fun i _ => hint_c i)) 2
  calc kyFan (cfc (fun y : ℝ => y ^ r) P * Q + cfc (fun y : ℝ => y ^ r) Q * P) k
      = ℓP (cfc (fun y : ℝ => y ^ r) P) + ℓQ (cfc (fun y : ℝ => y ^ r) Q) := by
        rw [← hℓM, hsplit]
    _ = ∫ t in Ioi 0, (ℓP (cfc (Real.rpowIntegrand₀₁ r t) P) +
          ℓQ (cfc (Real.rpowIntegrand₀₁ r t) Q)) ∂μ := by
        rw [heP, heQ, integral_add hiP hiQ]
    _ ≤ ∫ t in Ioi 0, 2 * ∑ i ∈ Finset.range k, c i * Real.rpowIntegrand₀₁ r t (c i) ∂μ :=
        setIntegral_mono_on (Integrable.add hiP hiQ) hiR measurableSet_Ioi hbound
    _ = 2 * ∑ i ∈ Finset.range k, c i * ∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t (c i) ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint_c i)]
        simp only [integral_const_mul]
    _ = 2 * ∑ i ∈ Finset.range k, c i ^ (1 + r) := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hc0 : 0 ≤ c i := singularValues_nonneg _ i
        rw [← (hμ _ hc0).2, Real.rpow_add' hc0 (by linarith [hr.1]), Real.rpow_one]

end Proof
