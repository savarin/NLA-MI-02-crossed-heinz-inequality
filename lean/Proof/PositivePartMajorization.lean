/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PositivePartOrder
public import Proof.PositiveSingularValues

/-!
# Weak majorization of the `phi` eigenvalues

Paper lines 363–389. With `W = L |Psi| L` and `W₀ = d(T)`, the decreasing eigenvalues satisfy
`phi(λ(W)) ≺_w phi(λ(W₀))`. For each cutoff `m = phi(d(theta))` the first step compares
decreasing eigenvalues through the two PSD dominations by `W_theta`; `phi` is applied only to
scalars, never as an operator-monotone function. The second step is the raised trace lemma, and
the last is the exact spectral cancellation. The cutoffs `phi(d(theta))` cover every entry of
the right list, which suffices for the positive-part criterion.
-/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m : ℕ}

/-- The positive-part criterion needs only the cutoffs at entries of the right list. -/
theorem weakMajorization_of_positivePartSum_at {n : ℕ} {u v : ℕ → ℝ}
    (hv : AntitoneOn v (Set.Iio n))
    (h : ∀ k < n, positivePartSum n u (v k) ≤ positivePartSum n v (v k)) :
    weakMajorization n u v := by
  intro k hk
  cases k with
  | zero => simp [prefixSum]
  | succ k =>
      have h₁ := prefixSum_le_cutoff (u := u) hk (v k)
      have h₂ := h k (by omega)
      have h₃ := prefixSum_eq_cutoff hv hk
      linarith

/-- Singular values of a PSD matrix lie below any strict bound on its operator norm. -/
theorem singularValues_lt_of_norm_lt {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef)
    {c : ℝ} (hc0 : 0 < c) (hc : ‖M‖ < c) (i : ℕ) : singularValues M i < c := by
  rw [singularValues_eq_eigDesc hM]
  by_cases hi : i < m
  · obtain ⟨j, hj⟩ := eigDesc_eq_eigenvalues hM.1 hi
    rw [hj]
    exact (eigenvalues_le_norm M hM.1 j).trans_lt hc
  · rwa [eigDesc_of_le hM.1 (not_lt.mp hi)]

/-- Singular values of a PSD matrix of norm below `1/2` lie in the domain of `phi`. -/
theorem singularValues_mem_phi_domain {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef)
    (hc : ‖M‖ < 1 / 2) (i : ℕ) : singularValues M i ∈ Ico (0 : ℝ) (1 / 2) :=
  ⟨singularValues_nonneg M i, singularValues_lt_of_norm_lt hM (by norm_num) hc i⟩

/-- The right list `d(T)` has norm below the pole of `phi`. -/
theorem rationalD_matrixF_norm_lt_half (D : Matrix (Fin m) (Fin m) ℂ) (hD : D.PosSemidef) :
    ‖cfc rationalD (matrixF D)‖ < 1 / 2 := by
  apply norm_cfc_lt (by norm_num)
  intro x hx
  have hx' := matrixF_spectrum_mem D hD x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (rationalD_nonneg hx'.1)]
  exact rationalD_lt_half hx'

/-- Sandwiches by `L` are bounded by `‖L²‖` times the middle norm. -/
theorem norm_normalL_sandwich_le (D E : Matrix (Fin m) (Fin m) ℂ) (hD : D.PosSemidef) :
    ‖normalL D * E * normalL D‖ ≤ ‖normalL D ^ 2‖ * ‖E‖ := by
  have hL : 0 ≤ normalL D := CFC.sqrt_nonneg _
  have hs : CFC.sqrt (normalL D ^ 2) = normalL D := by
    rw [pow_two, CFC.sqrt_mul_self _ hL]
  have h := norm_positive_sandwich_le (normalL D ^ 2) E (normalL_sq_posSemidef D hD)
  rwa [hs] at h

/-- One cutoff of the positive-part comparison, paper lines 374–381. -/
theorem positivePartSum_phi_le (D Z : Matrix (Fin m) (Fin m) ℂ) (hD : D.PosSemidef)
    (hZh : Z.IsHermitian) (hZ : Z * Z = 1) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    positivePartSum m
        (fun i => phi (singularValues (normalL D * cfc (abs : ℝ → ℝ) (normalPsi D Z) *
          normalL D) i)) (phi (rationalD θ)) ≤
      positivePartSum m (fun i => phi (singularValues (cfc rationalD (matrixF D)) i))
        (phi (rationalD θ)) := by
  obtain ⟨V, G, hG, hV, -, hsign, hcong, hPsi⟩ := exists_normalized_polar_sign D Z hD hZh hZ
  set L := normalL D with hLdef
  set T := matrixF D with hTdef
  set Ψ := normalPsi D Z with hΨdef
  set a := phi (rationalD θ) with hadef
  have hL : 0 ≤ L := CFC.sqrt_nonneg _
  have hT : T.PosSemidef := matrixF_posSemidef D hD
  have hTspec : ∀ x ∈ spectrum ℝ T, x ∈ Ico (0 : ℝ) 1 := matrixF_spectrum_mem D hD
  have hΨ : Ψ.IsHermitian := normalPsi_isHermitian D Z hD hZh
  have hL2 : L ^ 2 = cfc rationalF T := by
    rw [hLdef, hTdef, normalL_sq D hD, cfc_rationalF _ hT]
  -- The three PSD matrices of the first step.
  set Wθ := L * raisedTanh G θ * L with hWθdef
  set W := L * cfc (abs : ℝ → ℝ) Ψ * L with hWdef
  set Aθ := θ • L ^ 2 with hAθdef
  have hraise : raisedTanh G θ = cfc (fun x : ℝ => max |x| θ) Ψ := by
    rw [raisedTanh_eq_spectral_raise G hG θ, hPsi]
  have hWθpos : Wθ.PosSemidef :=
    (conjugate_nonneg_of_nonneg (raisedTanh_posSemidef G θ).nonneg hL).posSemidef
  have hWpos : W.PosSemidef :=
    (conjugate_nonneg_of_nonneg (cfc_nonneg (fun x _ => abs_nonneg x) :
      (0 : Matrix (Fin m) (Fin m) ℂ) ≤ cfc (abs : ℝ → ℝ) Ψ) hL).posSemidef
  have hApos : Aθ.PosSemidef := (normalL_sq_posSemidef D hD).smul hθ.1
  have hWle : W ≤ Wθ := by
    rw [hWdef, hWθdef, hraise]
    exact raised_sandwich_ge_abs L Ψ hL.posSemidef hΨ θ
  have hAle : Aθ ≤ Wθ := by
    rw [hAθdef, hWθdef, hraise]
    exact raised_sandwich_ge_cutoff L Ψ hL.posSemidef hΨ θ
  have hWθnorm : ‖Wθ‖ < 1 / 2 :=
    (norm_normalL_sandwich_le D _ hD).trans_lt (normal_raised_norm_product_lt_half D G hD hθ)
  have hdomθ := singularValues_mem_phi_domain hWθpos hWθnorm
  have hdom (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.PosSemidef) (hMle : M ≤ Wθ) (i : ℕ) :
      singularValues M i ∈ Ico (0 : ℝ) (1 / 2) ∧
        phi (singularValues M i) ≤ phi (singularValues Wθ i) := by
    have hle := singularValues_mono_of_le hM hWθpos hMle i
    have hmem : singularValues M i ∈ Ico (0 : ℝ) (1 / 2) :=
      ⟨singularValues_nonneg M i, hle.trans_lt (hdomθ i).2⟩
    exact ⟨hmem, phi_monotoneOn hmem (hdomθ i) hle⟩
  -- First step: compare decreasing eigenvalues, then apply scalar `phi`.
  have hstep1 : positivePartSum m (fun i => phi (singularValues W i)) a ≤
      (cfc (fun x => max (phi x - a) 0) Aθ).trace.re + (cfc phi Wθ).trace.re -
        (cfc phi Aθ).trace.re := by
    rw [re_trace_cfc_eq_sum_singularValues hApos, re_trace_cfc_eq_sum_singularValues hWθpos,
      re_trace_cfc_eq_sum_singularValues hApos, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := positivePart_le_of_common_upper _ _ _ a (hdom W hWpos hWle i).2
      (hdom Aθ hApos hAle i).2
    linarith
  -- Second step: the raised trace lemma.
  have hstep2 := normal_raised_trace_le V D G hD hG hV hsign hcong hθ
  -- Rewrite every remaining trace as a spectral function of `T`.
  have hAθT : Aθ = cfc (fun x => θ * rationalF x) T := by
    rw [hAθdef, hL2, cfc_const_mul θ rationalF T (continuousOn_matrix_spectrum T hT.1 _)]
  have hraisedT : L ^ 2 * cfc (fun x : ℝ => max x θ) T =
      cfc (fun x => max x θ * rationalF x) T := by
    rw [hL2, ← cfc_mul rationalF (fun x : ℝ => max x θ) T
      (continuousOn_matrix_spectrum T hT.1 _) (continuousOn_matrix_spectrum T hT.1 _)]
    congr 1
    funext x
    ring
  rw [hraisedT, cfc_comp_finite hT.1] at hstep2
  rw [hAθT, cfc_comp_finite hT.1, cfc_comp_finite hT.1] at hstep1
  have hcut := trace_cutoff_identity T hT.1 hTspec hθ
  have hright : positivePartSum m (fun i => phi (singularValues (cfc rationalD T) i)) a =
      (cfc (fun x => max (phi (rationalD x) - a) 0) T).trace.re := by
    have hW0 : (cfc rationalD T).PosSemidef :=
      (cfc_nonneg (fun x hx => rationalD_nonneg (hTspec x hx).1) :
        (0 : Matrix (Fin m) (Fin m) ℂ) ≤ cfc rationalD T).posSemidef
    rw [← cfc_comp_finite hT.1 rationalD (fun y => max (phi y - a) 0),
      re_trace_cfc_eq_sum_singularValues hW0]
    rfl
  rw [hright]
  linarith

/-- Weak majorization of the decreasing `phi` eigenvalues, paper display (major). -/
theorem phi_singularValues_weakMajorization (D Z : Matrix (Fin m) (Fin m) ℂ)
    (hD : D.PosSemidef) (hZh : Z.IsHermitian) (hZ : Z * Z = 1) :
    weakMajorization m
      (fun i => phi (singularValues (normalL D * cfc (abs : ℝ → ℝ) (normalPsi D Z) *
        normalL D) i))
      (fun i => phi (singularValues (cfc rationalD (matrixF D)) i)) := by
  have hT : (matrixF D).PosSemidef := matrixF_posSemidef D hD
  have hW0 : (cfc rationalD (matrixF D)).PosSemidef :=
    (cfc_nonneg (fun x hx => rationalD_nonneg (matrixF_spectrum_mem D hD x hx).1) :
      (0 : Matrix (Fin m) (Fin m) ℂ) ≤ cfc rationalD (matrixF D)).posSemidef
  have hdom := singularValues_mem_phi_domain hW0 (rationalD_matrixF_norm_lt_half D hD)
  apply weakMajorization_of_positivePartSum_at
  · intro i _ j _ hij
    exact phi_monotoneOn (hdom j) (hdom i) (singularValues_antitone _ hij)
  · intro k _
    obtain ⟨θ, hθ, hθk⟩ := rationalD_surjective_Ico (hdom k)
    have h := positivePartSum_phi_le D Z hD hZh hZ hθ
    rwa [hθk] at h

end Proof
