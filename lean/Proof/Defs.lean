/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Shared definitions for MI-02

Decreasing finite lists are represented by sequences and a separate length; entries after that
length do not enter any comparison. Singular values use Mathlib's zero-based, zero-padded list
for the corresponding linear map of complex Euclidean space.
-/

@[expose] public section

namespace Proof

open scoped MatrixOrder ComplexOrder

open scoped BigOperators

/-- Unbundled norm laws, matching the independent boundary's explicit norm structure. -/
structure IsUnitarilyInvariantNorm {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ N X
  eq_zero_iff : ∀ X, N X = 0 ↔ X = 0
  add_le : ∀ X Y, N (X + Y) ≤ N X + N Y
  smul : ∀ (c : ℂ) X, N (c • X) = ‖c‖ * N X
  unitary_invariant : ∀ (U V : Matrix.unitaryGroup (Fin n) ℂ) X,
    N ((U : Matrix (Fin n) (Fin n) ℂ) * X * (V : Matrix (Fin n) (Fin n) ℂ)) = N X

/-- Sum of the first `k` entries, indexed from zero. -/
def prefixSum (u : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, u i

/-- Initial-sum comparison through length `n`; decreasing order is imposed separately. -/
def weakMajorization (n : ℕ) (u v : ℕ → ℝ) : Prop :=
  ∀ k ≤ n, prefixSum u k ≤ prefixSum v k

/-- The sum of the positive parts above the real cutoff `a`. -/
def positivePartSum (n : ℕ) (u : ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, max (u i - a) 0

/-- Singular values of a complex square matrix, in decreasing order with zero padding. -/
noncomputable def singularValues {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℕ → ℝ :=
  fun i => (Matrix.toEuclideanLin M).singularValues i

/-- The Ky Fan `k`-sum, including the zero and full-length cases. -/
noncomputable def kyFan {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ :=
  prefixSum (singularValues M) k

end Proof
