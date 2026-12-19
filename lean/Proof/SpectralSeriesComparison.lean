/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralCoordinates

/-! # The series trace comparison in prescribed eigenbases -/

@[expose] public section

namespace Proof

open Matrix Set
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The nonnegative-series trace comparison retains the original bases of the scalar spectral functions. -/
theorem trace_cfc_sandwich_phi_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) (hg : ∀ y ∈ spectrum ℝ B, 0 ≤ g y)
    (hsmall : ‖cfc f A‖ * ‖cfc g B‖ < 1 / 2) :
    (cfc phi (CFC.sqrt (cfc f A) * cfc g B * CFC.sqrt (cfc f A))).trace.re ≤
      ∑ i, ∑ j, spectralOverlap A B hA hB i j * phi (f (hA.eigenvalues i) * g (hB.eigenvalues j)) := by
  let D := cfc f A
  let E := cfc g B
  let X := CFC.sqrt D * E * CFC.sqrt D
  have hD : D.PosSemidef := (cfc_nonneg hf).posSemidef
  have hE : E.PosSemidef := (cfc_nonneg hg).posSemidef
  have hX : X.PosSemidef :=
    (conjugate_nonneg_of_nonneg hE.nonneg (CFC.sqrt_nonneg D)).posSemidef
  have hd (i : Fin n) : 0 ≤ f (hA.eigenvalues i) := hf _ (hA.eigenvalues_mem_spectrum_real i)
  have he (j : Fin n) : 0 ≤ g (hB.eigenvalues j) := hg _ (hB.eigenvalues_mem_spectrum_real j)
  have hx (i : Fin n) : hX.1.eigenvalues i ∈ Ico (0 : ℝ) (1 / 2) :=
    ⟨hX.eigenvalues_nonneg i, (eigenvalues_le_norm X hX.1 i).trans_lt
      ((norm_positive_sandwich_le D E hD).trans_lt hsmall)⟩
  have hy (ij : Fin n × Fin n) : f (hA.eigenvalues ij.1) * g (hB.eigenvalues ij.2) ∈
      Ico (0 : ℝ) (1 / 2) := by
    refine ⟨mul_nonneg (hd _) (he _), ?_⟩
    exact (mul_le_mul (spectral_function_le_norm A hA f _) (spectral_function_le_norm B hB g _)
      (he _) (norm_nonneg D)).trans_lt hsmall
  have hh := phi_sum_le_of_power_sums hX.1.eigenvalues
    (fun ij : Fin n × Fin n => f (hA.eigenvalues ij.1) * g (hB.eigenvalues ij.2))
    (fun ij => spectralOverlap A B hA hB ij.1 ij.2) hx hy
    (fun ij => spectralOverlap_nonneg A B hA hB ij.1 ij.2) (fun p hp => ?_)
  · rw [re_trace_cfc_eq_sum_eigen X hX.1 phi]
    simpa only [Fintype.sum_prod_type] using hh
  · have hp0 : 0 ≤ p := le_trans zero_le_one hp
    have h := trace_sandwich_rpow_le D E hD hE p hp
    change (CFC.rpow X p).trace.re ≤ (CFC.rpow (cfc f A) p * CFC.rpow (cfc g B) p).trace.re at h
    rw [rpow_cfc_nonneg_finite A hA f hf p hp0, rpow_cfc_nonneg_finite B hB g hg p hp0,
      CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hX.nonneg, re_trace_cfc_eq_sum_eigen X hX.1,
      trace_cfc_mul_eq_overlap A B hA hB] at h
    simp only [Complex.ofReal_re] at h
    rw [Fintype.sum_prod_type]
    simp_rw [Real.mul_rpow (hd _) (he _)]
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold spectralOverlap
    ring

end Proof
