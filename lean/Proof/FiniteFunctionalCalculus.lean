/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MatrixFunctionalCalculus
public import Proof.LogTrace

/-! # Arbitrary real spectral functions on finite Hermitian matrices -/

@[expose] public section

namespace Proof

open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Every scalar function is continuous when restricted to a finite Hermitian spectrum. -/
theorem continuousOn_matrix_spectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range hA.eigenvalues).continuousOn f

/-- Finite-dimensional unitary covariance also applies to discontinuous cutoff functions. -/
theorem cfc_unitary_conjugate_finite {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((U : Matrix (Fin n) (Fin n) ℂ) * A * star (U : Matrix (Fin n) (Fin n) ℂ)) =
      (U : Matrix (Fin n) (Fin n) ℂ) * cfc f A * star (U : Matrix (Fin n) (Fin n) ℂ) := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  have hs : IsSelfAdjoint (φ A) := by
    change star (φ A) = φ A
    rw [← map_star, Matrix.star_eq_conjTranspose, hA.eq]
  have hh := StarAlgHomClass.map_cfc (R := ℝ) (S := ℂ) φ f A
    (continuousOn_matrix_spectrum A hA f)
    (by
      change Continuous (fun X : Matrix (Fin n) (Fin n) ℂ =>
        (U : Matrix (Fin n) (Fin n) ℂ) * X * star (U : Matrix (Fin n) (Fin n) ℂ))
      fun_prop) hA hs
  exact hh.symm

/-- Scalar negation commutes with arbitrary finite spectral functions. -/
theorem cfc_neg_argument_finite {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (-A) = cfc (fun x : ℝ => f (-x)) A := by
  have hsa : IsSelfAdjoint A := hA
  rw [← cfc_neg_id (R := ℝ) A hsa]
  exact (cfc_comp' (p := IsSelfAdjoint) f (fun x : ℝ => -x) A
    ((Set.finite_range hA.eigenvalues).image (fun x : ℝ => -x) |>.continuousOn f |>
      fun h => by simpa only [hA.spectrum_real_eq_range_eigenvalues] using h)
    (by fun_prop) hsa).symm

/-- A sign-reversing Hermitian unitary reverses every odd spectral function. -/
theorem cfc_odd_conjugate {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℂ))
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian)
    (hV : (V : Matrix (Fin n) (Fin n) ℂ).IsHermitian)
    (hsign : (V : Matrix (Fin n) (Fin n) ℂ) * G * V = -G)
    (b : ℝ → ℝ) (hodd : ∀ x, b (-x) = -b x) :
    (V : Matrix (Fin n) (Fin n) ℂ) * cfc b G * V = -cfc b G := by
  have hstar : star (V : Matrix (Fin n) (Fin n) ℂ) = V := hV.eq
  have hh := cfc_unitary_conjugate_finite V G hG b
  rw [hstar, hsign, cfc_neg_argument_finite G hG b] at hh
  rw [show (fun x : ℝ => b (-x)) = (fun x => -b x) from funext hodd, cfc_neg] at hh
  exact hh.symm

/-- At symmetric endpoints, the logarithmic trace difference is twice its negative initial value. -/
theorem trace_odd_log_conjugate {n : ℕ} (V : unitary (Matrix (Fin n) (Fin n) ℂ))
    (G R : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian) (hR : R.PosDef)
    (hV : (V : Matrix (Fin n) (Fin n) ℂ).IsHermitian)
    (hsign : (V : Matrix (Fin n) (Fin n) ℂ) * G * V = -G)
    (b : ℝ → ℝ) (hodd : ∀ x, b (-x) = -b x) :
    (cfc b G * (CFC.log ((V : Matrix (Fin n) (Fin n) ℂ) * R * V) - CFC.log R)).trace.re =
      -2 * (cfc b G * CFC.log R).trace.re := by
  have hv : (V : Matrix (Fin n) (Fin n) ℂ) * V = 1 := by
    simpa only [show star (V : Matrix (Fin n) (Fin n) ℂ) = V from hV.eq] using
      Unitary.coe_star_mul_self V
  have hl := log_unitary_conjugate V R hR
  rw [show star (V : Matrix (Fin n) (Fin n) ℂ) = V from hV.eq] at hl
  have hb := cfc_odd_conjugate V G hG hV hsign b hodd
  have ht : (cfc b G * ((V : Matrix (Fin n) (Fin n) ℂ) * CFC.log R * V)).trace =
      -(cfc b G * CFC.log R).trace := by
    calc
      _ = ((V : Matrix (Fin n) (Fin n) ℂ) * cfc b G * V * CFC.log R).trace := by
        calc
          _ = (cfc b G * V * CFC.log R * V).trace := by simp only [Matrix.mul_assoc]
          _ = ((V : Matrix (Fin n) (Fin n) ℂ) * (cfc b G * V * CFC.log R)).trace :=
            Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb, Matrix.neg_mul, Matrix.trace_neg]
  rw [hl, Matrix.mul_sub, Matrix.trace_sub, ht]
  simp only [Complex.sub_re, Complex.neg_re]
  ring

/-- The remaining logarithmic lemma follows once the analytic path increment is established. -/
theorem log_trace_nonpos_of_log_increment {n : ℕ}
    (V : unitary (Matrix (Fin n) (Fin n) ℂ)) (G R : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) (hR : R.PosDef)
    (hV : (V : Matrix (Fin n) (Fin n) ℂ).IsHermitian)
    (hsign : (V : Matrix (Fin n) (Fin n) ℂ) * G * V = -G)
    (b : ℝ → ℝ) (hodd : ∀ x, b (-x) = -b x)
    (hincrement : 2 * (cfc b G * G).trace.re ≤
      (cfc b G * (CFC.log ((V : Matrix (Fin n) (Fin n) ℂ) * R * V) - CFC.log R)).trace.re) :
    (cfc b G * (CFC.log R + G)).trace.re ≤ 0 := by
  rw [trace_odd_log_conjugate V G R hG hR hV hsign b hodd] at hincrement
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  linarith

end Proof
