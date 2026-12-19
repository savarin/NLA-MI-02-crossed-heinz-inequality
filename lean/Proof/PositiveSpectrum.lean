/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SingularValueDecomposition
public import Proof.SingularValueBasics
public import Proof.MatrixFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Positive matrices have a unitary singular-value diagonalization -/

@[expose] public section

namespace Proof

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- For a positive matrix, the two singular bases can be chosen equal. -/
theorem exists_unitary_positive_svd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.PosSemidef) :
    ∃ V : unitary (Matrix (Fin n) (Fin n) ℂ),
      M = (V : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i : Fin n => (singularValues M i.val : ℂ)) *
        star (V : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨U, V, heq⟩ := exists_unitary_svd M
  let A : Matrix (Fin n) (Fin n) ℂ := U
  let B : Matrix (Fin n) (Fin n) ℂ := V
  let S : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (singularValues M i.val : ℂ))
  let Q : Matrix (Fin n) (Fin n) ℂ := B * S * B.conjTranspose
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal
    (fun i => Complex.zero_le_real.mpr (singularValues_nonneg M _))
  have hQ : Q.PosSemidef := hS.mul_mul_conjTranspose_same B
  have hU : A.conjTranspose * A = 1 := Unitary.coe_star_mul_self U
  have hV : B.conjTranspose * B = 1 := Unitary.coe_star_mul_self V
  have hMS : M = A * S * B.conjTranspose := heq
  have hgram : M.conjTranspose * M = B * S * S * B.conjTranspose := by
    calc
      _ = (A * S * B.conjTranspose).conjTranspose * (A * S * B.conjTranspose) :=
        congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X.conjTranspose * X) hMS
      _ = B * S * (A.conjTranspose * A) * S * B.conjTranspose := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hS.isHermitian.eq]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]
  have hQsq : Q * Q = B * S * S * B.conjTranspose := by
    calc
      _ = B * S * (B.conjTranspose * B) * S * B.conjTranspose := by
        dsimp only [Q]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  have hsquare : M * M = Q * Q := by
    rw [← hQsq] at hgram
    simpa only [hM.isHermitian.eq] using hgram
  refine ⟨V, ?_⟩
  exact (CFC.mul_self_eq_mul_self_iff M Q hM.nonneg hQ.nonneg).mp hsquare

/-- The trace of a nonnegative power of a positive matrix is its singular-value power sum. -/
theorem trace_rpow_eq_sum_singular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.PosSemidef) (p : ℝ) (hp : 0 ≤ p) :
    (CFC.rpow M p).trace = ((∑ i : Fin n, singularValues M i.val ^ p : ℝ) : ℂ) := by
  obtain ⟨V, hV⟩ := exists_unitary_positive_svd M hM
  have hdiag : (diagonal (fun i : Fin n => (singularValues M i.val : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (singularValues_nonneg M _))
  have hh := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => (CFC.rpow X p).trace) hV
  rw [rpow_unitary_conjugate V _ hdiag p hp,
    rpow_real_diagonal _ (fun i => singularValues_nonneg M _) p hp, trace_mul_cycle] at hh
  have hunit : star (V : Matrix (Fin n) (Fin n) ℂ) * V = 1 := Unitary.coe_star_mul_self V
  rw [hunit, Matrix.one_mul, trace_diagonal] at hh
  simpa only [Complex.ofReal_sum] using hh

/-- Real trace version, convenient for ordered comparisons. -/
theorem re_trace_rpow_eq_sum_singular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.PosSemidef) (p : ℝ) (hp : 0 ≤ p) :
    (CFC.rpow M p).trace.re = ∑ i : Fin n, singularValues M i.val ^ p := by
  rw [trace_rpow_eq_sum_singular M hM p hp, Complex.ofReal_re]

end Proof
