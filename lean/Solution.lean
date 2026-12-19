/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof

/-! # Bourin's crossed-Heinz inequality: the statement repeated with its proof-library adapter -/

@[expose] public section

namespace Result

open scoped MatrixOrder ComplexOrder

/-- An arbitrary norm on complex `n × n` matrices, invariant under independent left and right
unitary multiplication. No normalization or submultiplicativity is required. -/
structure UnitarilyInvariantNorm (n : ℕ) where
  /-- The real-valued norm function. -/
  toFun : Matrix (Fin n) (Fin n) ℂ → ℝ
  /-- Nonnegativity. -/
  nonneg : ∀ X, 0 ≤ toFun X
  /-- Definiteness, including the norm of zero. -/
  eq_zero_iff : ∀ X, toFun X = 0 ↔ X = 0
  /-- The triangle inequality. -/
  add_le : ∀ X Y, toFun (X + Y) ≤ toFun X + toFun Y
  /-- Absolute homogeneity over all complex scalars. -/
  smul : ∀ (c : ℂ) X, toFun (c • X) = ‖c‖ * toFun X
  /-- Two-sided unitary invariance, for every pair of unitaries and every matrix. -/
  unitary_invariant : ∀ (U V : Matrix.unitaryGroup (Fin n) ℂ) X,
    toFun ((U : Matrix (Fin n) (Fin n) ℂ) * X *
      (V : Matrix (Fin n) (Fin n) ℂ)) = toFun X

/-- **MI-02 (Bourin).** The crossed-Heinz inequality for every unitarily invariant norm,
positive definite complex matrices of every order `n ≥ 1`,
and the full closed interval `t ∈ [0, 1]`.
Every matrix power in the conclusion uses the spectral functional calculus. -/
theorem main_theorem {n : ℕ} (hn : 1 ≤ n) (N : UnitarilyInvariantNorm n)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    N.toFun (CFC.rpow A t * CFC.rpow B (1 - t) +
      CFC.rpow B t * CFC.rpow A (1 - t)) ≤ N.toFun (A + B) := by
  exact Proof.main_theorem hn N.toFun
    { nonneg := N.nonneg, eq_zero_iff := N.eq_zero_iff, add_le := N.add_le,
      smul := N.smul, unitary_invariant := N.unitary_invariant } A B hA hB t ht

end Result
