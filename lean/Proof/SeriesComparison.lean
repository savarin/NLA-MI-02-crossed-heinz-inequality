/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ScalarSeries
public import Proof.TraceComparison

/-! # Transfer of nonnegative power comparisons to the MI-02 convex function -/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The nonnegative series transfers all powers at least one to `phi`. -/
theorem phi_sum_le_of_power_sums {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y w : κ → ℝ)
    (hx : ∀ i, x i ∈ Ico (0 : ℝ) (1 / 2))
    (hy : ∀ j, y j ∈ Ico (0 : ℝ) (1 / 2))
    (_hw : ∀ j, 0 ≤ w j)
    (hpower : ∀ p : ℝ, 1 ≤ p → ∑ i, x i ^ p ≤ ∑ j, w j * y j ^ p) :
    ∑ i, phi (x i) ≤ ∑ j, w j * phi (y j) := by
  classical
  have hL : HasSum (fun m => ∑ i, phiSeriesTerm m (x i)) (∑ i, phi (x i)) :=
    hasSum_sum (fun i _ => phi_hasSum_powers (hx i))
  have hR : HasSum (fun m => ∑ j, w j * phiSeriesTerm m (y j))
      (∑ j, w j * phi (y j)) :=
    hasSum_sum (fun j _ => (phi_hasSum_powers (hy j)).mul_left (w j))
  apply hasSum_le (fun m => ?_) hL hR
  have h1 := mul_le_mul_of_nonneg_left
    (hpower (m + 1) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith)) (by positivity : 0 ≤ (2 : ℝ) ^ m / (m + 1))
  have h2 := mul_le_mul_of_nonneg_left
    (hpower (m + 2) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith)) (by positivity : 0 ≤ (2 : ℝ) ^ m / (m + 2))
  have h3 := mul_le_mul_of_nonneg_left
    (hpower ((m : ℝ) + 3 / 2) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith))
    (by have := (radicalSeriesCoeff_pos m).le; positivity :
      0 ≤ ((2 : ℝ) ^ (m + 1) * radicalSeriesCoeff m) / ((m : ℝ) + 3 / 2))
  have hn1 (z : ℝ) : z ^ ((m : ℝ) + 1) = z ^ (m + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  have hn2 (z : ℝ) : z ^ ((m : ℝ) + 2) = z ^ (m + 2) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add, Real.rpow_natCast]
  simp_rw [hn1, mul_sum] at h1
  simp_rw [hn2, mul_sum] at h2
  simp_rw [mul_sum] at h3
  have hh := add_le_add (add_le_add h1 h2) h3
  simpa only [phiSeriesTerm, sum_add_distrib, mul_add, mul_left_comm, mul_assoc] using hh

/-- Real trace of a real functional calculus is the sum over its eigenvalues. -/
theorem re_trace_cfc_eq_sum_eigen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq f]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def,
    star_eq_conjTranspose]
  have hu : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).conjTranspose *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [trace_mul_cycle, hu, Matrix.one_mul, trace_diagonal]
  change (∑ i, (f (hA.eigenvalues i) : ℂ)).re = _
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- Eigenvalues of a Hermitian matrix are bounded above by its operator norm. -/
theorem eigenvalues_le_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (i : Fin n) : hA.eigenvalues i ≤ ‖A‖ :=
  (Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem (hA.eigenvalues_mem_spectrum_real i))

/-- A positive sandwich has norm at most the product of the two input norms. -/
theorem norm_positive_sandwich_le {n : ℕ} (D E : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosSemidef) :
    ‖CFC.sqrt D * E * CFC.sqrt D‖ ≤ ‖D‖ * ‖E‖ := by
  calc
    _ ≤ (‖CFC.sqrt D‖ * ‖E‖) * ‖CFC.sqrt D‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖D‖ * ‖E‖ := by
      rw [CFC.norm_sqrt D hD.nonneg, mul_right_comm, ← pow_two,
        Real.sq_sqrt (norm_nonneg D)]

/-- The full nonnegative-series trace comparison for the convex function used in MI-02. -/
theorem trace_sandwich_phi_le {n : ℕ} (D E : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosSemidef) (hE : E.PosSemidef) (hsmall : ‖D‖ * ‖E‖ < 1 / 2) :
    (cfc phi (CFC.sqrt D * E * CFC.sqrt D)).trace.re ≤
      ∑ i, ∑ j, spectralOverlap D E hD.1 hE.1 i j *
        phi (hD.1.eigenvalues i * hE.1.eigenvalues j) := by
  let X := CFC.sqrt D * E * CFC.sqrt D
  have hX : X.PosSemidef :=
    (conjugate_nonneg_of_nonneg hE.nonneg (CFC.sqrt_nonneg D)).posSemidef
  have hx (i : Fin n) : hX.1.eigenvalues i ∈ Ico (0 : ℝ) (1 / 2) :=
    ⟨hX.eigenvalues_nonneg i, (eigenvalues_le_norm X hX.1 i).trans_lt
      ((norm_positive_sandwich_le D E hD).trans_lt hsmall)⟩
  have hy (ij : Fin n × Fin n) :
      hD.1.eigenvalues ij.1 * hE.1.eigenvalues ij.2 ∈ Ico (0 : ℝ) (1 / 2) := by
    refine ⟨mul_nonneg (hD.eigenvalues_nonneg _) (hE.eigenvalues_nonneg _), ?_⟩
    exact (mul_le_mul (eigenvalues_le_norm D hD.1 _) (eigenvalues_le_norm E hE.1 _)
      (hE.eigenvalues_nonneg _) (norm_nonneg D)).trans_lt hsmall
  have hh := phi_sum_le_of_power_sums hX.1.eigenvalues
    (fun ij : Fin n × Fin n => hD.1.eigenvalues ij.1 * hE.1.eigenvalues ij.2)
    (fun ij => spectralOverlap D E hD.1 hE.1 ij.1 ij.2) hx hy
    (fun ij => spectralOverlap_nonneg D E hD.1 hE.1 ij.1 ij.2) (fun p hp => ?_)
  · rw [re_trace_cfc_eq_sum_eigen X hX.1 phi]
    simpa only [Fintype.sum_prod_type] using hh
  · have h := trace_sandwich_rpow_le D E hD hE p hp
    change (CFC.rpow X p).trace.re ≤ (CFC.rpow D p * CFC.rpow E p).trace.re at h
    simp only [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hX.nonneg,
      CFC.rpow_eq_cfc_real hD.nonneg, CFC.rpow_eq_cfc_real hE.nonneg] at h
    rw [re_trace_cfc_eq_sum_eigen X hX.1] at h
    rw [trace_cfc_mul_eq_overlap D E hD.1 hE.1] at h
    simp only [Complex.ofReal_re] at h
    rw [Fintype.sum_prod_type]
    simp_rw [Real.mul_rpow (hD.eigenvalues_nonneg _) (hE.eigenvalues_nonneg _)]
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold spectralOverlap
    ring

end Proof
