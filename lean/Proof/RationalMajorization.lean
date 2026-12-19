/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PositivePartMajorization
public import Proof.SignedDomination

/-!
# The normalized rational weak majorization

Paper lines 391–413: for `D ≥ 0` and a Hermitian involution `Z`, every Ky Fan sum of
`X = L Psi L H` is at most that of `d(D)`. The chain is the product bound, signed domination
`-W ≤ L Psi L ≤ W`, scalar supporting lines of `phi` with weights `h_i = phi'(w⁰_i)`, and the
common decreasing order of `H`, `W₀` and `d(D)` as monotone functions of `D`.
-/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m : ℕ}

/-- Ky Fan sums stop growing after the matrix size. -/
theorem kyFan_eq_kyFan_size (M : Matrix (Fin m) (Fin m) ℂ) {k : ℕ} (hk : m ≤ k) :
    kyFan M k = kyFan M m := by
  unfold kyFan prefixSum
  rw [← Finset.sum_range_add_sum_Ico _ hk,
    Finset.sum_eq_zero (fun i hi => singularValues_eq_zero_of_dim_le M (Finset.mem_Ico.mp hi).1),
    add_zero]

/-- The weights match the derivative of `phi`, paper display (match). -/
theorem scalar_phiPrime_weight {δ : ℝ} (hδ : 0 ≤ δ) :
    phiPrime (rationalD (rationalF δ)) = 1 + 2 * δ := by
  have h1 : 0 < 1 + δ := by linarith
  have hf : rationalF δ ∈ Ico (0 : ℝ) 1 :=
    ⟨rationalF_nonneg hδ, by unfold rationalF; rw [div_lt_one h1]; linarith⟩
  rw [phi_deriv_match hf]
  unfold rationalF
  have h2 : 1 - δ / (1 + δ) ≠ 0 := by
    rw [one_sub_div h1.ne']
    exact div_ne_zero (by linarith) h1.ne'
  field_simp
  ring

/-- `d(D) = H d(T)` on eigenvalues. -/
theorem scalar_weight_mul {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 + 2 * δ) * rationalD (rationalF δ) = rationalD δ := by
  have h1 : 0 < 1 + δ := by linarith
  have h2 : 0 < 1 + 2 * δ := by linarith
  unfold rationalD rationalF
  rw [show (1 : ℝ) + δ / (1 + δ) = (1 + 2 * δ) / (1 + δ) by field_simp; ring]
  field_simp

/-- The rational inequality after normalization: `s(X) ≺_w λ(d(D))`. -/
theorem rational_kyFan_le (D Z : Matrix (Fin m) (Fin m) ℂ) (hD : D.PosSemidef)
    (hZh : Z.IsHermitian) (hZ : Z * Z = 1) (k : ℕ) :
    kyFan (normalX D Z) k ≤ kyFan (matrixD D) k := by
  wlog hk : k ≤ m generalizing k
  · rw [kyFan_eq_kyFan_size _ (not_le.mp hk).le, kyFan_eq_kyFan_size _ (not_le.mp hk).le]
    exact this m le_rfl
  obtain ⟨V, G, hG, hV, -, hsign, hcong, hPsi⟩ := exists_normalized_polar_sign D Z hD hZh hZ
  set L := normalL D with hLdef
  set Ψ := normalPsi D Z with hΨdef
  set H := normalH D with hHdef
  set Y := L * Ψ * L with hYdef
  set W := L * cfc (abs : ℝ → ℝ) Ψ * L with hWdef
  set W0 := cfc rationalD (matrixF D) with hW0def
  have hL : 0 ≤ L := CFC.sqrt_nonneg _
  have hstarL : star L = L := (IsSelfAdjoint.of_nonneg hL).star_eq
  have hΨ : Ψ.IsHermitian := normalPsi_isHermitian D Z hD hZh
  have hcΨ (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ Ψ) := continuousOn_matrix_spectrum Ψ hΨ f
  have hcD (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ D) := continuousOn_matrix_spectrum D hD.1 f
  have habs : (0 : Matrix (Fin m) (Fin m) ℂ) ≤ cfc (abs : ℝ → ℝ) Ψ :=
    cfc_nonneg (fun x _ => abs_nonneg x)
  have hWpos : W.PosSemidef := (conjugate_nonneg_of_nonneg habs hL).posSemidef
  -- Signed domination `-W ≤ Y ≤ W`.
  have hYW : ∀ j, kyFan Y j ≤ kyFan W j := by
    intro j
    have hY : Y.IsHermitian := by
      have h : IsSelfAdjoint (star L * Ψ * L) := IsSelfAdjoint.conjugate' hΨ L
      rwa [hstarL] at h
    have hlow : -W ≤ Y := by
      have hle : -cfc (abs : ℝ → ℝ) Ψ ≤ Ψ := by
        have h := cfc_mono (p := IsSelfAdjoint) (a := Ψ) (f := fun x : ℝ => -|x|)
          (g := fun x : ℝ => x) (fun x _ => neg_abs_le x) (hcΨ _) (hcΨ _)
        rwa [cfc_id' (p := IsSelfAdjoint) ℝ Ψ hΨ, cfc_neg (abs : ℝ → ℝ) Ψ] at h
      have h := positive_sandwich_mono L _ _ hL.posSemidef hle
      simpa only [Matrix.mul_neg, Matrix.neg_mul] using h
    have hupp : Y ≤ W := by
      have hle : Ψ ≤ cfc (abs : ℝ → ℝ) Ψ := by
        have h := cfc_mono (p := IsSelfAdjoint) (a := Ψ) (f := fun x : ℝ => x)
          (g := (abs : ℝ → ℝ)) (fun x _ => le_abs_self x) (hcΨ _) (hcΨ _)
        rwa [cfc_id' (p := IsSelfAdjoint) ℝ Ψ hΨ] at h
      exact positive_sandwich_mono L _ _ hL.posSemidef hle
    exact kyFan_le_of_signed_domination hY hWpos hlow hupp j
  -- The weights `h_i`, the right list `w⁰_i` and `d(D)` as monotone functions of `D`.
  have hHcfc : H = cfc (fun x : ℝ => 1 + 2 * x) D := by
    rw [cfc_add (a := D) (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => 2 * x) (hcD _) (hcD _),
      cfc_const_one ℝ D, cfc_const_mul_id (2 : ℝ) D, two_smul, hHdef, normalH, add_assoc]
  have hsH : ∀ i < m, singularValues H i = 1 + 2 * singularValues D i := by
    intro i hi
    rw [hHcfc]
    exact singularValues_cfc_of_monotoneOn hD (fun x _ y _ hxy => by linarith)
      (fun x hx => by linarith) hi
  have hW0cfc : W0 = cfc (fun x => rationalD (rationalF x)) D := by
    rw [hW0def, ← cfc_rationalF D hD, cfc_comp_finite hD.1]
  have hsW0 : ∀ i < m, singularValues W0 i = rationalD (rationalF (singularValues D i)) := by
    intro i hi
    rw [hW0cfc]
    exact singularValues_cfc_of_monotoneOn hD
      (fun x hx y hy hxy => rationalD_monotoneOn (rationalF_nonneg hx) (rationalF_nonneg hy)
        (rationalF_monotoneOn hx hy hxy))
      (fun x hx => rationalD_nonneg (rationalF_nonneg hx)) hi
  have hsd : ∀ i < m, singularValues (matrixD D) i = rationalD (singularValues D i) := by
    intro i hi
    rw [← cfc_rationalD D hD]
    exact singularValues_cfc_of_monotoneOn hD rationalD_monotoneOn
      (fun x hx => rationalD_nonneg hx) hi
  -- Both lists lie in the domain of `phi`.
  have hraise0 : raisedTanh G 0 = cfc (abs : ℝ → ℝ) Ψ := by
    rw [raisedTanh_eq_spectral_raise G hG 0, ← hPsi]
    exact cfc_congr (fun x _ => max_eq_left (abs_nonneg x))
  have hWnorm : ‖W‖ < 1 / 2 := by
    rw [hWdef, ← hraise0]
    exact (norm_normalL_sandwich_le D _ hD).trans_lt
      (normal_raised_norm_product_lt_half D G hD (by norm_num))
  have hWdom := singularValues_mem_phi_domain hWpos hWnorm
  have hW0pos : W0.PosSemidef :=
    (cfc_nonneg (fun x hx => rationalD_nonneg (matrixF_spectrum_mem D hD x hx).1) :
      (0 : Matrix (Fin m) (Fin m) ℂ) ≤ W0).posSemidef
  have hW0dom := singularValues_mem_phi_domain hW0pos (rationalD_matrixF_norm_lt_half D hD)
  have hsupport : ∀ i < m, singularValues H i * (singularValues W i - singularValues W0 i) ≤
      phi (singularValues W i) - phi (singularValues W0 i) := by
    intro i hi
    rw [show singularValues H i = phiPrime (singularValues W0 i) by
      rw [hsH i hi, hsW0 i hi, scalar_phiPrime_weight (singularValues_nonneg D i)]]
    exact phi_supportingLine (hW0dom i) (hWdom i)
  calc kyFan (normalX D Z) k = kyFan (Y * H) k := by
        rw [normalized_product_eq_of_posSemidef D Z hD hZh]
    _ ≤ ∑ i ∈ range k, singularValues Y i * singularValues H i := kyFan_mul_le Y H k
    _ = ∑ i ∈ range k, singularValues H i * singularValues Y i :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ ≤ ∑ i ∈ range k, singularValues H i * singularValues W i :=
        weakMajorization_weighted (fun j _ => hYW j) (fun i _ => singularValues_nonneg H i)
          ((singularValues_antitone H).antitoneOn _)
    _ ≤ ∑ i ∈ range k, singularValues H i * singularValues W0 i :=
        weighted_supportingLine_le phi (phi_singularValues_weakMajorization D Z hD hZh hZ)
          hsupport hk
    _ = ∑ i ∈ range k, singularValues (matrixD D) i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
        rw [hsH i hi', hsW0 i hi', hsd i hi', scalar_weight_mul (singularValues_nonneg D i)]
    _ = kyFan (matrixD D) k := rfl

end Proof
