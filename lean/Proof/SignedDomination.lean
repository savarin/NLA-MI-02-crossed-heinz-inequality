/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PositiveSingularValues
public import Proof.KyFanNorms
public import Proof.SingularValueProduct
public import Proof.Support.IsometryFamilies

/-!
# Signed domination and Ky Fan sums

Paper lines 399–403: if `-W ≤ Y ≤ W` with `Y` Hermitian, then `s(Y) ≺_w λ(W)`.
With the spectral sign `S` of `Y`, `|Y| = S Y` is dominated by the pinching
`(W + S W S) / 2`; its Ky Fan sums are at most those of `W` by unitary invariance.
-/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder

variable {m : ℕ}

/-- Left multiplication by a unitary matrix preserves every singular value. -/
theorem singularValues_unitary_mul {S : Matrix (Fin m) (Fin m) ℂ} (hS : Sᴴ * S = 1)
    (M : Matrix (Fin m) (Fin m) ℂ) : singularValues (S * M) = singularValues M := by
  funext i
  have hnorm : ∀ x, ‖Matrix.toEuclideanLin (S * M) x‖ = ‖Matrix.toEuclideanLin M x‖ := by
    intro x
    rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply]
    set v := Matrix.toEuclideanLin M x
    have hsq : ‖Matrix.toEuclideanLin S v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, hS, Matrix.toLpLin_one,
        LinearMap.id_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact le_antisymm (MI02.Support.singularValues_mono_of_norm_le _ _ (fun x => (hnorm x).le) i)
    (MI02.Support.singularValues_mono_of_norm_le _ _ (fun x => (hnorm x).ge) i)

/-- Conjugating by a Hermitian unitary preserves every singular value. -/
theorem singularValues_hermitian_unitary_conj {S : Matrix (Fin m) (Fin m) ℂ}
    (hSh : S.IsHermitian) (hS : S * S = 1) {W : Matrix (Fin m) (Fin m) ℂ}
    (hW : W.IsHermitian) : singularValues (S * W * S) = singularValues W := by
  have hSS : Sᴴ * S = 1 := by rw [hSh.eq, hS]
  rw [Matrix.mul_assoc, singularValues_unitary_mul hSS, ← singularValues_star (W * S)]
  rw [show star (W * S) = S * W by
    rw [star_mul, show star S = S from hSh.eq, show star W = W from hW.eq]]
  exact singularValues_unitary_mul hSS W

/-- The spectral sign, with value one at zero. -/
noncomputable def spectralSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem spectralSign_mul_self (x : ℝ) : spectralSign x * spectralSign x = 1 := by
  unfold spectralSign
  split_ifs <;> norm_num

theorem spectralSign_mul_id (x : ℝ) : spectralSign x * x = |x| := by
  unfold spectralSign
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

/-- Signed domination: `-W ≤ Y ≤ W` gives every Ky Fan comparison. -/
theorem kyFan_le_of_signed_domination {Y W : Matrix (Fin m) (Fin m) ℂ} (hY : Y.IsHermitian)
    (hW : W.PosSemidef) (hlow : -W ≤ Y) (hupp : Y ≤ W) (k : ℕ) : kyFan Y k ≤ kyFan W k := by
  set S := cfc spectralSign Y with hSdef
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ Y) := continuousOn_matrix_spectrum Y hY f
  have hSh : S.IsHermitian := cfc_isHermitian_finite Y _
  have hSS : S * S = 1 := by
    rw [hSdef, ← cfc_mul _ _ Y (hcont _) (hcont _)]
    rw [cfc_congr (g := fun _ => (1 : ℝ)) (fun x _ => spectralSign_mul_self x)]
    exact cfc_const_one ℝ Y
  have hSY : S * Y = cfc (abs : ℝ → ℝ) Y := by
    have h := cfc_mul spectralSign (fun x : ℝ => x) Y (hcont _) (hcont _)
    rw [cfc_id' (p := IsSelfAdjoint) ℝ Y hY] at h
    rw [hSdef, ← h]
    exact cfc_congr (fun x _ => spectralSign_mul_id x)
  have hYS : Y * S = cfc (abs : ℝ → ℝ) Y := by
    have h := cfc_mul (fun x : ℝ => x) spectralSign Y (hcont _) (hcont _)
    rw [cfc_id' (p := IsSelfAdjoint) ℝ Y hY] at h
    rw [hSdef, ← h]
    exact cfc_congr (fun x _ => by rw [mul_comm]; exact spectralSign_mul_id x)
  set A := cfc (abs : ℝ → ℝ) Y with hAdef
  have hA : A.PosSemidef :=
    (cfc_nonneg (fun x _ => abs_nonneg x) : (0 : Matrix (Fin m) (Fin m) ℂ) ≤ A).posSemidef
  have hstarS : star S = S := hSh.eq
  have hSWS : (S * W * S).PosSemidef := by
    have h := star_left_conjugate_nonneg hW.nonneg S
    rw [hstarS] at h
    exact h.posSemidef
  set P := (1 / 2 : ℂ) • (W + S * W * S) with hPdef
  have hcoe (r : ℝ) (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := Complex.zero_le_real.mpr hr
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    simpa using hcoe (1 / 2) (by norm_num)
  have hP : P.PosSemidef := (hW.add hSWS).smul hhalf
  -- The pinching dominates `|Y|`.
  have hAP : A ≤ P := by
    have h1 := star_left_conjugate_nonneg (sub_nonneg.mpr hupp) (1 + S)
    have h2 := star_left_conjugate_nonneg (sub_nonneg.mpr hlow) (1 - S)
    rw [star_add, star_one, hstarS] at h1
    rw [star_sub, star_one, hstarS] at h2
    have hsum := add_nonneg h1 h2
    have hid : (1 + S) * (W - Y) * (1 + S) + (1 - S) * (Y - -W) * (1 - S) =
        (4 : ℂ) • (P - A) := by
      have e1 : (1 + S) * (W - Y) * (1 + S) + (1 - S) * (Y - -W) * (1 - S) =
          W + W + S * W * S + S * W * S - S * Y - S * Y - Y * S - Y * S := by
        noncomm_ring
      rw [e1, hSY, hYS, hPdef]
      module
    rw [hid] at hsum
    have h4 : (0 : Matrix (Fin m) (Fin m) ℂ) ≤ (1 / 4 : ℂ) • ((4 : ℂ) • (P - A)) :=
      (hsum.posSemidef.smul (by simpa using hcoe (1 / 4) (by norm_num))).nonneg
    rw [smul_smul, show (1 / 4 : ℂ) * 4 = 1 by norm_num, one_smul] at h4
    exact sub_nonneg.mp h4
  -- Singular values of `Y` are those of `|Y|`.
  have hYA : singularValues Y = singularValues A := by
    rw [← hSY, singularValues_unitary_mul (by rw [hSh.eq, hSS]) Y]
  calc kyFan Y k = ∑ i ∈ range k, singularValues A i := by
        unfold kyFan prefixSum
        rw [hYA]
    _ ≤ ∑ i ∈ range k, singularValues P i :=
        Finset.sum_le_sum (fun i _ => singularValues_mono_of_le hA hP hAP i)
    _ = kyFan P k := rfl
    _ ≤ ‖(1 / 2 : ℂ)‖ * (kyFan W k + kyFan (S * W * S) k) := by
        rw [hPdef, kyFan_smul]
        exact mul_le_mul_of_nonneg_left (kyFan_add_le _ _ k) (norm_nonneg _)
    _ = kyFan W k := by
        have hk : kyFan (S * W * S) k = kyFan W k := by
          unfold kyFan
          rw [singularValues_hermitian_unitary_conj hSh hSS hW.1]
        rw [hk]
        norm_num
        ring

end Proof
