/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralTrace
public import Proof.MatrixLogarithms

/-! # The commutator sign in the logarithmic trace argument for MI-02

The differentiated logarithmic integral and its uniform domination are separate analytic steps.
-/

@[expose] public section

namespace Proof

open Matrix Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Matrix commutator, with the convention in the source paper. -/
def matrixComm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ := A * B - B * A

/-- Cyclicity transfers one commutator from the right factor to the left factor. -/
theorem trace_mul_commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B Q C : Matrix ι ι ℂ) :
    (B * matrixComm Q C).trace = (matrixComm B Q * C).trace := by
  simp only [matrixComm, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [← Matrix.mul_assoc B Q C, ← Matrix.mul_assoc B C Q, Matrix.trace_mul_cycle B C Q]

/-- Diagonal commutators expose the nonnegative scalar differences exactly. -/
theorem trace_diagonal_double_commutator {n : ℕ} (b g : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q.IsHermitian) :
    (diagonal (fun i => (b i : ℂ)) *
      matrixComm Q (matrixComm Q (diagonal (fun i => (g i : ℂ))))).trace =
      ((∑ i, ∑ j, (b i - b j) * (g i - g j) * ‖Q i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_mul_commutator]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hQij : Q j i = star (Q i j) := by
    exact (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j i) hQ.eq).symm
  simp only [matrixComm, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hQij]
  calc
    _ = (((b i - b j : ℝ) : ℂ) * ((g i - g j : ℝ) : ℂ)) * (Q i j * star (Q i j)) := by
      push_cast
      ring
    _ = _ := by
      rw [show Q i j * star (Q i j) = (‖Q i j‖ ^ 2 : ℝ) by
        rw [show star (Q i j) = starRingEnd ℂ (Q i j) from rfl, Complex.ofReal_pow]
        exact Complex.mul_conj' (Q i j)]
      push_cast
      ring

/-- Unitary conjugation preserves trace. -/
theorem trace_unitary_conjugate {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U A).trace = A.trace := by
  change ((U : Matrix (Fin n) (Fin n) ℂ) * A * star (U : Matrix (Fin n) (Fin n) ℂ)).trace = _
  rw [trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- Every real function increasing on `G` gives the double-commutator sign used in Lemma 2. -/
theorem trace_double_commutator_nonneg {n : ℕ} (G Q : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) (hQ : Q.IsHermitian) (b : ℝ → ℝ) (hb : Monotone b) :
    0 ≤ (cfc b G * matrixComm Q (matrixComm Q G)).trace.re := by
  let U := hG.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  let Q₀ := φ.symm Q
  let D := diagonal (fun i => (hG.eigenvalues i : ℂ))
  let B := diagonal (fun i => (b (hG.eigenvalues i) : ℂ))
  have hQD : Q₀.IsHermitian := by
    change star (φ.symm Q) = φ.symm Q
    rw [← map_star, Matrix.star_eq_conjTranspose, hQ.eq]
  have hGdiag : G = φ D := hG.spectral_theorem
  have hBdiag : cfc b G = φ B := by
    rw [hG.cfc_eq b]
    rfl
  have hm (A C : Matrix (Fin n) (Fin n) ℂ) :
      φ (matrixComm A C) = matrixComm (φ A) (φ C) := by
    simp only [matrixComm, map_sub, map_mul]
  have ht : (cfc b G * matrixComm Q (matrixComm Q G)).trace =
      (B * matrixComm Q₀ (matrixComm Q₀ D)).trace := by
    calc
      _ = (φ B * matrixComm (φ Q₀) (matrixComm (φ Q₀) (φ D))).trace := by
        rw [← hBdiag, ← hGdiag, show φ Q₀ = Q from φ.apply_symm_apply Q]
      _ = (φ (B * matrixComm Q₀ (matrixComm Q₀ D))).trace := by
        rw [map_mul, hm, hm]
      _ = _ := trace_unitary_conjugate U _
  rw [ht, trace_diagonal_double_commutator _ _ Q₀ hQD, Complex.ofReal_re]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg _ (sq_nonneg _)
  rcases le_total (hG.eigenvalues i) (hG.eigenvalues j) with hij | hji
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hb hij)) (sub_nonpos.mpr hij)
  · exact mul_nonneg (sub_nonneg.mpr (hb hji)) (sub_nonneg.mpr hji)

end Proof
