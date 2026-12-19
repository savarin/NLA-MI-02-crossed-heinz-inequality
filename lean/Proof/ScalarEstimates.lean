/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ScalarChordBound
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The two scalar estimates in MI-02, paper lines 248–306 -/

@[expose] public section

namespace Proof

open Set

noncomputable section

/-- The difference of the two scalar spectral functions. -/
def scalarF (ρ x : ℝ) : ℝ := phi (ρ * rationalF x) - phi (rationalD x)

/-- Nonnegative weights on the scalar interval. -/
theorem beta_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ beta x := by
  unfold beta
  positivity

/-- The scalar weight increases on the positive half-line. -/
theorem beta_monotoneOn : MonotoneOn beta (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  unfold beta
  have hx₀ : 0 ≤ x := hx
  have hy₀ : 0 ≤ y := hy
  nlinarith

/-- Derivative of the logarithmic coordinate, with its pole excluded. -/
theorem omega_hasDerivAt {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    HasDerivAt omega (2 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hq := ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) hm.ne'
  have hl := hq.log (ne_of_gt (div_pos hp hm))
  convert hl using 1
  · rfl
  · simp only [Pi.div_apply, id_eq]
    have hsq : 1 - x ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hx.1, hx.2])
    field_simp [hp.ne', hm.ne', hsq]; ring


/-- The logarithmic derivative is nonnegative on the interval of use. -/
theorem omega_deriv_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ 2 / (1 - x ^ 2) := by
  apply div_nonneg (by norm_num)
  nlinarith [hx.1, hx.2]

/-- Products `s f(x)` remain inside the interval of definition of `phi`. -/
theorem scaled_rationalF_mem {x s : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Ico (0 : ℝ) 1) : s * rationalF x ∈ Ico (0 : ℝ) (1 / 2) := by
  have hf := rationalF_nonneg hx.1
  constructor
  · exact mul_nonneg hs.1 hf
  · have hle : s * rationalF x ≤ 1 * rationalF x :=
      mul_le_mul_of_nonneg_right hs.2.le hf
    nlinarith [rationalF_lt_half hx]

/-- The scalar derivative matching written in the coordinates used by the two estimates. -/
theorem scalar_derivative_match {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    rationalF s * phiPrime (s * rationalF s) = beta s * (2 / (1 - s ^ 2)) := by
  rw [← rationalD_eq_mul, phi_deriv_match hs]
  have hp : 0 < 1 + s := by linarith [hs.1]
  have hm : 0 < 1 - s := by linarith [hs.2]
  have hq : 1 - s ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hs.1, hs.2])
  unfold rationalF beta
  field_simp [hp.ne', hm.ne', hq]; ring


/-- Multiplying by the argument preserves the monotonicity needed in the oriented integral. -/
theorem mul_phiPrime_scaled_mono {a b s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s)
    (hsa : s * a ∈ Ico (0 : ℝ) (1 / 2)) (hsb : s * b ∈ Ico (0 : ℝ) (1 / 2)) :
    a * phiPrime (s * a) ≤ b * phiPrime (s * b) := by
  exact mul_le_mul hab
    (phiPrime_monotoneOn hsa hsb (mul_le_mul_of_nonneg_left hab hs))
    (phiPrime_nonneg hsa) (ha.trans hab)

/-- The derivative of `phi(s f(x))` for a fixed `x`. -/
theorem phi_scaled_hasDerivAt {x s : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => phi (r * rationalF x))
      (rationalF x * phiPrime (s * rationalF x)) s := by
  convert (phi_hasDerivAt (scaled_rationalF_mem hx hs).2).comp s
    ((hasDerivAt_id s).mul_const (rationalF x)) using 1 <;>
      simp only [Function.comp_def, id_eq, one_mul, mul_comm]

/-- A closed-interval derivative criterion, keeping endpoint continuity explicit. -/
theorem monotoneOn_Icc_of_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hsign : ∀ s ∈ Icc a b, 0 ≤ f' s) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · intro s hs
    exact (hf s hs).continuousAt.continuousWithinAt
  · intro s hs
    exact (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hf s (interior_subset hs)).deriv]
    exact hsign s (interior_subset hs)

/-- The nonpositive version of the same closed-interval criterion. -/
theorem antitoneOn_Icc_of_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hsign : ∀ s ∈ Icc a b, f' s ≤ 0) : AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · intro s hs
    exact (hf s hs).continuousAt.continuousWithinAt
  · intro s hs
    exact (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hf s (interior_subset hs)).deriv]
    exact hsign s (interior_subset hs)

/-- The first scalar estimate, with either orientation and with boundary equalities. -/
theorem scalar_plus {x ρ : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    scalarF ρ x ≤ beta ρ * (omega ρ - omega x) := by
  let H : ℝ → ℝ := fun s => phi (s * rationalF x) - beta ρ * omega s
  let H' : ℝ → ℝ := fun s => rationalF x * phiPrime (s * rationalF x) -
    beta ρ * (2 / (1 - s ^ 2))
  have hH (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : HasDerivAt H (H' s) s :=
    (phi_scaled_hasDerivAt hx hs).sub ((omega_hasDerivAt hs).const_mul (beta ρ))
  have hbound : H ρ ≤ H x := by
    rcases le_total x ρ with hxρ | hρx
    · have hdom : Icc x ρ ⊆ Ico (0 : ℝ) 1 :=
        fun s hs => ⟨hx.1.trans hs.1, hs.2.trans_lt hρ.2⟩
      have hanti : AntitoneOn H (Icc x ρ) := by
        apply antitoneOn_Icc_of_hasDerivAt (fun s hs => hH s (hdom hs))
        intro s hs
        have h₁ := mul_phiPrime_scaled_mono (rationalF_nonneg hx.1)
          (rationalF_monotoneOn hx.1 (hdom hs).1 hs.1) (hdom hs).1
          (scaled_rationalF_mem hx (hdom hs)) (scaled_rationalF_mem (hdom hs) (hdom hs))
        rw [scalar_derivative_match (hdom hs)] at h₁
        have h₂ := mul_le_mul_of_nonneg_right
          (beta_monotoneOn (hdom hs).1 hρ.1 hs.2) (omega_deriv_nonneg (hdom hs))
        dsimp only [H']
        linarith
      exact hanti ⟨le_rfl, hxρ⟩ ⟨hxρ, le_rfl⟩ hxρ
    · have hdom : Icc ρ x ⊆ Ico (0 : ℝ) 1 :=
        fun s hs => ⟨hρ.1.trans hs.1, hs.2.trans_lt hx.2⟩
      have hmono : MonotoneOn H (Icc ρ x) := by
        apply monotoneOn_Icc_of_hasDerivAt (fun s hs => hH s (hdom hs))
        intro s hs
        have h₁ := mul_phiPrime_scaled_mono (rationalF_nonneg (hdom hs).1)
          (rationalF_monotoneOn (hdom hs).1 hx.1 hs.2) (hdom hs).1
          (scaled_rationalF_mem (hdom hs) (hdom hs)) (scaled_rationalF_mem hx (hdom hs))
        rw [scalar_derivative_match (hdom hs)] at h₁
        have h₂ := mul_le_mul_of_nonneg_right
          (beta_monotoneOn hρ.1 (hdom hs).1 hs.1) (omega_deriv_nonneg (hdom hs))
        dsimp only [H']
        linarith
      exact hmono ⟨le_rfl, hρx⟩ ⟨hρx, le_rfl⟩ hρx
  dsimp only [H] at hbound
  rw [← rationalD_eq_mul] at hbound
  unfold scalarF
  nlinarith

/-- The logarithmic coordinate vanishes at zero. -/
theorem omega_zero : omega 0 = 0 := by simp [omega]

/-- The elementary lower bound on the logarithmic coordinate, including `x = 0`. -/
theorem omega_ge_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 2 * x ≤ omega x := by
  have hdom : Icc (0 : ℝ) x ⊆ Ico (0 : ℝ) 1 :=
    fun s hs => ⟨hs.1, hs.2.trans_lt hx.2⟩
  have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) x) :
      HasDerivAt (fun r => omega r - 2 * r) (2 / (1 - s ^ 2) - 2) s := by
    convert (omega_hasDerivAt (hdom hs)).sub ((hasDerivAt_id s).const_mul 2) using 1
    · funext r
      rfl
    · simp only [mul_one]
  have hmono : MonotoneOn (fun r => omega r - 2 * r) (Icc (0 : ℝ) x) := by
    apply monotoneOn_Icc_of_hasDerivAt hD
    intro s hs
    have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1, (hdom hs).2]
    have hfrac : 2 ≤ 2 / (1 - s ^ 2) := (le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg s])
    linarith
  have h := hmono ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
  change omega 0 - 2 * 0 ≤ omega x - 2 * x at h
  rw [omega_zero] at h
  linarith

/-- The logarithmic coordinate is nonnegative for the nonnegative scalar inputs. -/
theorem omega_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ omega x := by
  linarith [omega_ge_two_mul hx, hx.1]

/-- The second scalar estimate, with the zero, equality, and opposite-order cases included. -/
theorem scalar_minus {x ρ : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    scalarF ρ x ≤ beta ρ * omega x := by
  by_cases hx0 : x = 0
  · subst x
    simp [scalarF, rationalF, rationalD, omega, phi_zero]
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  by_cases hxρ : x < ρ
  · have hchord := scalar_chord_bound hxpos hxρ hρ.2
    have hfactor := radical_chord_factor hxpos hxρ hρ.2
    have hm : 0 < 1 - x := by linarith [hx.2]
    have hmul := mul_le_mul_of_nonneg_left hfactor (div_nonneg hx.1 hm.le)
    have hleft : x / (1 - x) * ((ρ - x) * (1 + radicalRatio (ρ * rationalF x))) =
        x * (ρ - x) / (1 - x) * (1 + radicalRatio (ρ * rationalF x)) := by ring
    have hright : x / (1 - x) * (ρ * (1 + ρ) * (1 - x)) = x * ρ * (1 + ρ) := by
      field_simp [hm.ne']
    rw [hleft, hright] at hmul
    have homega := mul_le_mul_of_nonneg_left (omega_ge_two_mul hx) (beta_nonneg hρ.1)
    have heq : beta ρ * (2 * x) = x * ρ * (1 + ρ) := by unfold beta; ring
    rw [heq] at homega
    exact (hchord.trans hmul).trans homega
  · have hρx : ρ ≤ x := le_of_not_gt hxρ
    have harg₁ := scaled_rationalF_mem hx hρ
    have harg₂ : rationalD x ∈ Ico (0 : ℝ) (1 / 2) :=
      ⟨rationalD_nonneg hx.1, rationalD_lt_half hx⟩
    have horder : ρ * rationalF x ≤ rationalD x := by
      rw [rationalD_eq_mul]
      exact mul_le_mul_of_nonneg_right hρx (rationalF_nonneg hx.1)
    have hφ := phi_monotoneOn harg₁ harg₂ horder
    have hright := mul_nonneg (beta_nonneg hρ.1) (omega_nonneg hx)
    unfold scalarF
    linarith

end
end Proof
