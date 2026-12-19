/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WeakMajorization
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Symmetric gauge comparison by duality

The real-vector norm argument in paper lines 68–75. No differentiability or particular family
of norms is assumed.
-/

@[expose] public section

namespace Proof

open Finset
open scoped BigOperators

variable {n : ℕ}

/-- Hahn-Banach supplies a supporting linear functional for every real seminorm. -/
theorem exists_seminorm_normer (p : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, f x = p x ∧ ∀ y, f y ≤ p y := by
  by_cases hx : x = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [hx]
    · intro y
      exact apply_nonneg p y
  · let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {x}
    let e : ℝ ≃ₗ[ℝ] S := LinearEquiv.toSpanNonzeroSingleton ℝ (Fin n → ℝ) x hx
    let f : S →ₗ[ℝ] ℝ := (p x) • e.symm.toLinearMap
    have he (r : ℝ) : (e r : Fin n → ℝ) = r • x := by
      exact congrArg Subtype.val
        (LinearEquiv.toSpanNonzeroSingleton_apply ℝ (Fin n → ℝ) x hx r)
    have hf : ∀ y : S, f y ≤ p (y : Fin n → ℝ) := by
      intro y
      obtain ⟨r, rfl⟩ := e.surjective y
      calc
        f (e r) = p x * r := by simp [f]
        _ ≤ ‖r‖ * p x := by
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_right (Real.le_norm_self r) (apply_nonneg p x)
        _ = p (e r : Fin n → ℝ) := by
          rw [he, map_smul_eq_mul]
    obtain ⟨g, hg, hgp⟩ := Module.Dual.exists_extension_of_le_seminorm_real S f hf
    refine ⟨g, ?_, ?_⟩
    · have h := hg (e 1)
      rw [he, one_smul] at h
      simpa [f] using h
    · intro y
      exact (le_abs_self _).trans (hgp y)

/-- Coordinates of a real functional on the standard basis. -/
theorem functional_eq_sum (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  conv_lhs => rw [← (Pi.basisFun ℝ (Fin n)).sum_repr x]
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  simp [map_smul, Pi.basisFun_apply, mul_comm]

/-- A choice of signs which turns any real coefficient into its absolute value. -/
noncomputable def coefficientSign (a : Fin n → ℝ) (i : Fin n) : ℝ := if 0 ≤ a i then 1 else -1

/-- Every chosen sign has absolute value one, including at zero. -/
theorem abs_coefficientSign (a : Fin n → ℝ) (i : Fin n) : |coefficientSign a i| = 1 := by
  unfold coefficientSign
  split_ifs <;> norm_num

/-- Multiplying a coefficient by its chosen sign gives its absolute value. -/
theorem mul_coefficientSign (a : Fin n → ℝ) (i : Fin n) :
    a i * coefficientSign a i = |a i| := by
  unfold coefficientSign
  split_ifs with hi
  · simp [abs_of_nonneg hi]
  · simp [abs_of_neg (lt_of_not_ge hi)]

/-- A seminorm invariant under absolute values is invariant under these signs. -/
theorem seminorm_sign_mul (p : Seminorm ℝ (Fin n → ℝ))
    (hp : ∀ x : Fin n → ℝ, p (fun i => |x i|) = p x)
    (a z : Fin n → ℝ) : p (fun i => coefficientSign a i * z i) = p z := by
  rw [← hp (fun i => coefficientSign a i * z i)]
  simp_rw [abs_mul, abs_coefficientSign, one_mul]
  exact hp z

/-- Absolute coefficients preserve dual domination for an absolute-value invariant norm. -/
theorem abs_coefficients_dominated (p : Seminorm ℝ (Fin n → ℝ))
    (hp : ∀ x : Fin n → ℝ, p (fun i => |x i|) = p x)
    (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ y, f y ≤ p y) (z : Fin n → ℝ) :
    (∑ i, |f (Pi.single i 1)| * z i) ≤ p z := by
  let a : Fin n → ℝ := fun i => f (Pi.single i 1)
  have h := hf (fun i => coefficientSign a i * z i)
  rw [functional_eq_sum, seminorm_sign_mul p hp a z] at h
  change (∑ i, a i * (coefficientSign a i * z i)) ≤ p z at h
  simp only [← mul_assoc, mul_coefficientSign] at h
  exact h

/-- Permuting dominated coefficients preserves domination for a permutation-invariant seminorm. -/
theorem perm_coefficients_dominated (p : Seminorm ℝ (Fin n → ℝ))
    (hp : ∀ (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), p (z ∘ σ) = p z)
    (a : Fin n → ℝ) (ha : ∀ z, (∑ i, a i * z i) ≤ p z)
    (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    (∑ i, a (σ i) * z i) ≤ p z := by
  calc
    (∑ i, a (σ i) * z i) = ∑ j, a j * z (σ.symm j) := by
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.sum_comp σ (fun j => a j * z (σ.symm j)))
    _ ≤ p (z ∘ σ.symm) := ha (z ∘ σ.symm)
    _ = p z := hp z σ.symm

/-- The weighted initial-sum comparison written with finite weight vectors. -/
theorem weakMajorization_weighted_fin {u v : ℕ → ℝ} (huv : weakMajorization n u v)
    (w : Fin n → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw : Antitone w) :
    (∑ i : Fin n, w i * u i) ≤ ∑ i : Fin n, w i * v i := by
  let w' : ℕ → ℝ := fun i => if hi : i < n then w ⟨i, hi⟩ else 0
  have hw'₀ : ∀ i < n, 0 ≤ w' i := by
    intro i hi
    simpa [w', hi] using hw₀ ⟨i, hi⟩
  have hw' : AntitoneOn w' (Set.Iio n) := by
    intro i hi j hj hij
    have h := hw (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
    simpa [w', show i < n from hi, show j < n from hj] using h
  have h := weakMajorization_weighted huv hw'₀ hw'
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => w' i * u i) n,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ => w' i * v i) n] at h
  simpa [w'] using h

/-- A symmetric gauge respects initial-sum comparison of nonnegative decreasing lists. -/
theorem symmetricGauge_mono_weakMajorization (p : Seminorm ℝ (Fin n → ℝ))
    (hpabs : ∀ x : Fin n → ℝ, p (fun i => |x i|) = p x)
    (hpperm : ∀ (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), p (x ∘ σ) = p x)
    {u v : ℕ → ℝ} (hu : AntitoneOn u (Set.Iio n)) (hu₀ : ∀ i < n, 0 ≤ u i)
    (huv : weakMajorization n u v) :
    p (fun i : Fin n => u i) ≤ p (fun i : Fin n => v i) := by
  let x : Fin n → ℝ := fun i => u i
  let y : Fin n → ℝ := fun i => v i
  obtain ⟨f, hfx, hf⟩ := exists_seminorm_normer p x
  let a : Fin n → ℝ := fun i => f (Pi.single i 1)
  let b : Fin n → ℝ := fun i => |a i|
  let σ := Tuple.sortDesc b
  let w : Fin n → ℝ := b ∘ σ
  have hw : Antitone w := Tuple.antitone_sortDesc b
  have hw₀ : ∀ i, 0 ≤ w i := fun i => abs_nonneg _
  have hx : Antitone x := fun i j hij => hu i.isLt j.isLt hij
  have habsdom : ∀ z, (∑ i, b i * z i) ≤ p z :=
    abs_coefficients_dominated p hpabs f hf
  have hsortdom : (∑ i, w i * y i) ≤ p y :=
    perm_coefficients_dominated p hpperm b habsdom σ y
  have hsort : (∑ i, b i * x i) ≤ ∑ i, w i * x i := by
    have h := (hx.monovary hw).sum_mul_comp_perm_le_sum_mul (σ := σ.symm)
    simpa only [w, Function.comp_apply, Equiv.apply_symm_apply, mul_comm] using h
  calc
    p x = f x := hfx.symm
    _ = ∑ i, a i * x i := functional_eq_sum f x
    _ ≤ ∑ i, b i * x i := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (hu₀ i i.isLt)
    _ ≤ ∑ i, w i * x i := hsort
    _ ≤ ∑ i, w i * y i := weakMajorization_weighted_fin huv w hw₀ hw
    _ ≤ p y := hsortdom

end Proof
