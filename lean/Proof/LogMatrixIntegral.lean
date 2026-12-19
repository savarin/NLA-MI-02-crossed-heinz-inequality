/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LogScalarIntegral
public import Proof.FiniteFunctionalCalculus
public import Proof.LogResolvent
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The matrix logarithm as a convergent resolvent integral -/

@[expose] public section

namespace Proof

open Matrix Set MeasureTheory
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

/-- Real diagonal matrices as a real linear map. -/
def spectralRealDiagonalLinearMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun d := diagonal (fun i => (d i : ℂ))
  map_add' a b := by
    simp only [Pi.add_apply, Complex.ofReal_add, ← Matrix.diagonal_add]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq]
      rfl
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ h, smul_zero]

/-- A fixed eigenbasis supplies a continuous real linear map from scalar spectral coordinates. -/
def realSpectralMap {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℂ)) :
    (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (((Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U).toAlgEquiv.toLinearMap.restrictScalars ℝ).comp
    (spectralRealDiagonalLinearMap n)).toContinuousLinearMap

/-- Its concrete matrix formula. -/
theorem realSpectralMap_apply {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℂ)) (d : Fin n → ℝ) :
    realSpectralMap U d = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => (d i : ℂ)) * star (U : Matrix (Fin n) (Fin n) ℂ) := by
  rfl

/-- Every real spectral function is the linear spectral map on its coordinate vector. -/
theorem cfc_eq_realSpectralMap {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.IsHermitian) (f : ℝ → ℝ) :
    cfc f P = realSpectralMap hP.eigenvectorUnitary (fun i => f (hP.eigenvalues i)) := by
  rw [hP.cfc_eq f]
  rfl

/-- The scalar resolvent agrees with the nonsingular matrix inverse after a nonnegative shift. -/
theorem cfc_shifted_resolvent {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosDef) (x : ℝ) (hx : 0 ≤ x) :
    cfc (fun r : ℝ => (r + x)⁻¹) P = (P + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by
  have hs : IsSelfAdjoint P := hP.isHermitian
  have hn (r : ℝ) (hr : r ∈ spectrum ℝ P) : r + x ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (hP.isStrictlyPositive.spectrum_pos hr) hx)
  rw [cfc_inv (fun r : ℝ => r + x) P hn,
    cfc_add_const x (fun r : ℝ => r) P (by fun_prop) hs, cfc_id' ℝ P,
    ← Matrix.nonsing_inv_eq_ringInverse, Algebra.algebraMap_eq_smul_one]

/-- In the fixed eigenbasis, the logarithmic resolvent integrand is the scalar coordinate vector. -/
theorem logarithmic_integrand_spectral {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosDef) (x : ℝ) (hx : 0 ≤ x) :
    (1 + x)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - (P + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      realSpectralMap hP.1.eigenvectorUnitary
        (fun i => (1 + x)⁻¹ - (hP.1.eigenvalues i + x)⁻¹) := by
  rw [← cfc_shifted_resolvent P hP x hx]
  have hc : (1 + x)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) = cfc (fun _ : ℝ => (1 + x)⁻¹) P := by
    rw [cfc_const (p := IsSelfAdjoint) ((1 + x)⁻¹) P hP.isHermitian,
      Algebra.algebraMap_eq_smul_one]
  rw [hc, cfc_eq_realSpectralMap P hP.1, cfc_eq_realSpectralMap P hP.1, ← map_sub]
  rfl

/-- The matrix logarithmic resolvent integrand is absolutely integrable. -/
theorem logarithmic_integrand_integrableOn {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosDef) :
    IntegrableOn (fun x : ℝ => (1 + x)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (P + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) (Ioi 0) := by
  have hv : IntegrableOn (fun x : ℝ => fun i : Fin n =>
      (1 + x)⁻¹ - (hP.1.eigenvalues i + x)⁻¹) (Ioi 0) :=
    integrable_pi_iff.mpr (fun i => log_resolvent_integrableOn (hP.eigenvalues_pos i))
  apply ((realSpectralMap hP.1.eigenvectorUnitary).integrable_comp hv).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (logarithmic_integrand_spectral P hP x hx.le).symm

/-- The full matrix logarithm is the convergent improper resolvent integral. -/
theorem matrix_log_eq_integral_resolvent {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosDef) :
    CFC.log P = ∫ x : ℝ in Ioi 0, ((1 + x)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (P + x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) := by
  have hv : IntegrableOn (fun x : ℝ => fun i : Fin n =>
      (1 + x)⁻¹ - (hP.1.eigenvalues i + x)⁻¹) (Ioi 0) :=
    integrable_pi_iff.mpr (fun i => log_resolvent_integrableOn (hP.eigenvalues_pos i))
  rw [CFC.log, cfc_eq_realSpectralMap P hP.1 Real.log]
  calc
    _ = realSpectralMap hP.1.eigenvectorUnitary
        (∫ x : ℝ in Ioi 0, fun i : Fin n => (1 + x)⁻¹ - (hP.1.eigenvalues i + x)⁻¹) := by
      congr 1
      ext i
      rw [eval_integral (integrable_pi_iff.mp hv) i, ← log_eq_integral_resolvent (hP.eigenvalues_pos i)]
    _ = ∫ x : ℝ in Ioi 0, realSpectralMap hP.1.eigenvectorUnitary
        (fun i => (1 + x)⁻¹ - (hP.1.eigenvalues i + x)⁻¹) :=
      ((realSpectralMap hP.1.eigenvectorUnitary).integral_comp_comm hv).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (logarithmic_integrand_spectral P hP x hx.le).symm

end
end Proof
