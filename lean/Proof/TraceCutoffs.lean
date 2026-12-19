/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ScalarCutoffs
public import Proof.SeriesComparison

/-! # Spectral trace cancellation for the positive-part step in MI-02 -/

@[expose] public section

namespace Proof

open Matrix Set Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The scalar cutoff cancellation lifts to the exact spectral trace identity. -/
theorem trace_cutoff_identity {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsHermitian)
    (hTspec : ∀ x ∈ spectrum ℝ T, x ∈ Ico (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    (cfc (fun x : ℝ => max (phi (θ * rationalF x) - phi (rationalD θ)) 0) T).trace.re +
      (cfc (fun x : ℝ => phi (max x θ * rationalF x)) T).trace.re -
      (cfc (fun x : ℝ => phi (θ * rationalF x)) T).trace.re =
      (cfc (fun x : ℝ => max (phi (rationalD x) - phi (rationalD θ)) 0) T).trace.re := by
  simp only [re_trace_cfc_eq_sum_eigen T hT]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact scalar_cutoff_identity (hTspec _ (hT.eigenvalues_mem_spectrum_real i)) hθ

/-- Compare positive parts through a common upper argument, without operator monotonicity. -/
theorem positivePart_le_of_common_upper (u a c m : ℝ) (hu : u ≤ c) (ha : a ≤ c) :
    max (u - m) 0 ≤ max (a - m) 0 + c - a := by
  apply max_le
  · linarith [le_max_left (a - m) 0]
  · linarith [le_max_right (a - m) 0]

/-- The scalar bound sums to the first positive-part trace comparison after eigenvalue ordering. -/
theorem positivePart_sum_le_of_common_upper {ι : Type*} [Fintype ι]
    (u a c : ι → ℝ) (m : ℝ) (hu : ∀ i, u i ≤ c i) (ha : ∀ i, a i ≤ c i) :
    (∑ i, max (u i - m) 0) ≤
      (∑ i, max (a i - m) 0) + (∑ i, c i) - ∑ i, a i := by
  classical
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => positivePart_le_of_common_upper (u i) (a i) (c i) m (hu i) (ha i))
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib] using h

end Proof
