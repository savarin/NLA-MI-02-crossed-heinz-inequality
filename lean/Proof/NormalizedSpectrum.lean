/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MatrixRationalFunctions
public import Proof.SignCayley
public import Proof.SeriesComparison
public import Proof.RaisedScalar
public import Proof.FiniteFunctionalCalculus

/-! # Strict spectral bounds for the normalized raised matrices -/

@[expose] public section

namespace Proof

open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized rational coordinate has operator norm strictly less than one. -/
theorem matrixF_norm_lt_one (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    ‖matrixF D‖ < 1 := by
  rw [← cfc_rationalF D hD]
  apply norm_cfc_lt (by norm_num)
  intro x hx
  have hx0 := spectrum_nonneg_of_nonneg hD.nonneg hx
  rw [Real.norm_eq_abs, abs_of_nonneg (rationalF_nonneg hx0)]
  unfold rationalF
  exact (div_lt_one (by linarith : 0 < 1 + x)).mpr (by linarith)

/-- Every spectral argument of `T` lies in the scalar estimates' interval. -/
theorem matrixF_spectrum_mem (D : Matrix ι ι ℂ) (hD : D.PosSemidef)
    (x : ℝ) (hx : x ∈ spectrum ℝ (matrixF D)) : x ∈ Ico (0 : ℝ) 1 := by
  refine ⟨spectrum_nonneg_of_nonneg (matrixF_posSemidef D hD).nonneg hx, ?_⟩
  exact ((Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem hx)).trans_lt
    (matrixF_norm_lt_one D hD)

/-- The square normalization has norm strictly below the pole of `phi`. -/
theorem normalL_sq_norm_lt_half (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    ‖normalL D ^ 2‖ < 1 / 2 := by
  rw [normalL_sq D hD, ← cfc_rationalF (matrixF D) (matrixF_posSemidef D hD)]
  apply norm_cfc_lt (by norm_num)
  intro x hx
  have hx' := matrixF_spectrum_mem D hD x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (rationalF_nonneg hx'.1)]
  exact rationalF_lt_half hx'

/-- The normalized hyperbolic factor has norm strictly below one. -/
theorem tanh_matrix_norm_lt_one (G : Matrix ι ι ℂ) : ‖cfc Real.tanh G‖ < 1 := by
  exact norm_cfc_lt (by norm_num) (fun x _ => by simpa only [Real.norm_eq_abs] using Real.abs_tanh_lt_one x)

/-- The raised absolute hyperbolic factor. -/
noncomputable def raisedTanh (G : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  cfc (fun g : ℝ => max |Real.tanh g| θ) G

/-- Raising the absolute hyperbolic factor is exactly the spectral raise of `Psi = tanh G`. -/
theorem raisedTanh_eq_spectral_raise {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : G.IsHermitian) (θ : ℝ) :
    raisedTanh G θ = cfc (fun x : ℝ => max |x| θ) (cfc Real.tanh G) := by
  have hraise : ContinuousOn (fun x : ℝ => max |x| θ) (Real.tanh '' spectrum ℝ G) := by
    rw [hG.spectrum_real_eq_range_eigenvalues]
    exact ((Set.finite_range hG.eigenvalues).image Real.tanh).continuousOn _
  exact cfc_comp' (p := IsSelfAdjoint) (fun x : ℝ => max |x| θ) Real.tanh G hraise
    (continuousOn_matrix_spectrum G hG Real.tanh) hG

/-- It is positive semidefinite even at the zero cutoff. -/
theorem raisedTanh_posSemidef (G : Matrix ι ι ℂ) (θ : ℝ) : (raisedTanh G θ).PosSemidef := by
  exact (cfc_nonneg (fun x _ => (abs_nonneg (Real.tanh x)).trans (le_max_left _ _))).posSemidef

/-- Raising at a permitted cutoff preserves the strict norm bound. -/
theorem raisedTanh_norm_lt_one (G : Matrix ι ι ℂ) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    ‖raisedTanh G θ‖ < 1 := by
  apply norm_cfc_lt (by norm_num)
  intro x _
  rw [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg (Real.tanh x)).trans (le_max_left _ _))]
  exact max_lt (Real.abs_tanh_lt_one x) hθ.2

/-- The norm product is within the convergence interval of the nonnegative trace series. -/
theorem normal_raised_norm_product_lt_half (D G : Matrix ι ι ℂ) (hD : D.PosSemidef)
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    ‖normalL D ^ 2‖ * ‖raisedTanh G θ‖ < 1 / 2 := by
  calc
    _ ≤ ‖normalL D ^ 2‖ * 1 :=
      mul_le_mul_of_nonneg_left (raisedTanh_norm_lt_one G hθ).le (norm_nonneg _)
    _ < 1 / 2 := by rw [mul_one]; exact normalL_sq_norm_lt_half D hD

/-- The normalization square is positive semidefinite. -/
theorem normalL_sq_posSemidef (D : Matrix ι ι ℂ) (hD : D.PosSemidef) :
    (normalL D ^ 2).PosSemidef := by
  rw [normalL_sq D hD]
  exact matrixF_posSemidef _ (matrixF_posSemidef D hD)

/-- The normalized raised sandwich satisfies the full `phi` trace comparison. -/
theorem normal_raised_trace_comparison {n : ℕ} (D G : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosSemidef) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    let A := normalL D ^ 2
    let E := raisedTanh G θ
    let hA : A.PosSemidef := normalL_sq_posSemidef D hD
    (cfc phi (normalL D * E * normalL D)).trace.re ≤
      ∑ i, ∑ j, spectralOverlap A E hA.1 (raisedTanh_posSemidef G θ).1 i j *
        phi (hA.1.eigenvalues i * (raisedTanh_posSemidef G θ).1.eigenvalues j) := by
  dsimp only
  have hL : 0 ≤ normalL D := CFC.sqrt_nonneg _
  have hA : (normalL D ^ 2).PosSemidef := by
    rw [normalL_sq D hD]
    exact matrixF_posSemidef _ (matrixF_posSemidef D hD)
  have hh := trace_sandwich_phi_le (normalL D ^ 2) (raisedTanh G θ) hA
    (raisedTanh_posSemidef G θ) (normal_raised_norm_product_lt_half D G hD hθ)
  have hs : CFC.sqrt (normalL D ^ 2) = normalL D := by
    rw [pow_two, CFC.sqrt_mul_self _ hL]
  rw [hs] at hh
  exact hh

end Proof
