/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UnitarilyInvariantNorms
public import Proof.SingularValueProduct

/-!
# Reduction from fractional powers

Endpoint and adjoint identities for paper lines 125–145. The integral reduction remains open.
-/

@[expose] public section

namespace Proof

open scoped MatrixOrder ComplexOrder

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}

/-- At `t = 0` the crossed expression is the sum, with the factors in the reversed order. -/
theorem crossed_zero (hA : A.PosDef) (hB : B.PosDef) :
    CFC.rpow A 0 * CFC.rpow B (1 - 0) +
      CFC.rpow B 0 * CFC.rpow A (1 - 0) = A + B := by
  simp only [CFC.rpow_eq_pow, sub_zero, CFC.rpow_zero A hA.posSemidef.nonneg,
    CFC.rpow_zero B hB.posSemidef.nonneg, CFC.rpow_one A hA.posSemidef.nonneg,
    CFC.rpow_one B hB.posSemidef.nonneg, one_mul, add_comm]

/-- At `t = 1` the crossed expression is the sum. -/
theorem crossed_one (hA : A.PosDef) (hB : B.PosDef) :
    CFC.rpow A 1 * CFC.rpow B (1 - 1) +
      CFC.rpow B 1 * CFC.rpow A (1 - 1) = A + B := by
  simp only [CFC.rpow_eq_pow, sub_self, CFC.rpow_zero A hA.posSemidef.nonneg,
    CFC.rpow_zero B hB.posSemidef.nonneg, CFC.rpow_one A hA.posSemidef.nonneg,
    CFC.rpow_one B hB.posSemidef.nonneg, mul_one]

/-- Taking adjoints exchanges `t` and `1-t` in the crossed expression. -/
theorem crossed_adjoint (t : ℝ) :
    star (CFC.rpow A t * CFC.rpow B (1 - t) +
      CFC.rpow B t * CFC.rpow A (1 - t)) =
    CFC.rpow A (1 - t) * CFC.rpow B t +
      CFC.rpow B (1 - t) * CFC.rpow A t := by
  have hAt : IsSelfAdjoint (CFC.rpow A t) := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hBt : IsSelfAdjoint (CFC.rpow B t) := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hAq : IsSelfAdjoint (CFC.rpow A (1 - t)) := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hBq : IsSelfAdjoint (CFC.rpow B (1 - t)) := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  rw [star_add, star_mul, star_mul, hAt.star_eq, hBt.star_eq, hAq.star_eq, hBq.star_eq]
  exact add_comm _ _

/-- Adjoint invariance follows from the singular-value characterization of a UI norm. -/
theorem norm_star (N : Matrix (Fin n) (Fin n) ℂ → ℝ) (hN : IsUnitarilyInvariantNorm N)
    (M : Matrix (Fin n) (Fin n) ℂ) : N (star M) = N M := by
  rw [norm_eq_singularDiagonal (star M) N hN, norm_eq_singularDiagonal M N hN,
    singularValues_star]

/-- Endpoint identities and adjoint invariance reduce the full interval to the lower half. -/
theorem crossed_norm_le_of_lowerHalf
    (N : Matrix (Fin n) (Fin n) ℂ → ℝ) (hN : IsUnitarilyInvariantNorm N)
    (hA : A.PosDef) (hB : B.PosDef)
    (hlower : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
      N (CFC.rpow A s * CFC.rpow B (1 - s) +
        CFC.rpow B s * CFC.rpow A (1 - s)) ≤ N (A + B))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    N (CFC.rpow A t * CFC.rpow B (1 - t) +
      CFC.rpow B t * CFC.rpow A (1 - t)) ≤ N (A + B) := by
  by_cases h0 : t = 0
  · subst t
    rw [crossed_zero hA hB]
  by_cases h1 : t = 1
  · subst t
    rw [crossed_one hA hB]
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 h1
  by_cases hhalf : t ≤ 1 / 2
  · exact hlower t ⟨ht0, hhalf⟩
  · have hs : 1 - t ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
      constructor <;> linarith
    have h := norm_star N hN (CFC.rpow A (1 - t) * CFC.rpow B (1 - (1 - t)) +
      CFC.rpow B (1 - t) * CFC.rpow A (1 - (1 - t)))
    rw [crossed_adjoint, show (1 : ℝ) - (1 - t) = t by ring] at h
    rw [h]
    simpa only [show (1 : ℝ) - (1 - t) = t by ring] using hlower (1 - t) hs

end Proof
