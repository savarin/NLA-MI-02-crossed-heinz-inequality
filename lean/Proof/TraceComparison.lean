/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CompoundSpectral
public import Proof.PositiveSpectrum
public import Proof.PositiveApproximation
public import Proof.LogMajorization
public import Proof.SandwichPower
public import Proof.WeakMajorization
public import Proof.SpectralTrace

/-! # Initial-product and trace comparisons for the sandwich power in MI-02 -/

@[expose] public section

namespace Proof

open Matrix Set Filter Topology
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The sandwich-power comparison holds for every initial singular-value product. -/
theorem sandwich_initial_product_le {n : ℕ} (D E : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosDef) (hE : E.PosDef) (p : ℝ) (hp : 1 ≤ p) (k : ℕ) (hk : k ≤ n) :
    (∏ i : Fin k, singularValues (CFC.sqrt D * E * CFC.sqrt D) i.val) ^ p ≤
      ∏ i : Fin k,
        singularValues (CFC.rpow D (p / 2) * CFC.rpow E p * CFC.rpow D (p / 2)) i.val := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have h := norm_sandwich_rpow_le (compoundMatrix k D) (compoundMatrix k E)
    (compoundMatrix_posDef k D hD) (compoundMatrix_posDef k E hE) p hp
  rw [← compoundMatrix_sqrt k D hD.posSemidef,
    ← compoundMatrix_rpow k D hD.posSemidef (p / 2) (by positivity),
    ← compoundMatrix_rpow k E hE.posSemidef p hp0,
    ← compoundMatrix_mul, ← compoundMatrix_mul,
    ← compoundMatrix_mul, ← compoundMatrix_mul] at h
  simpa only [norm_compoundMatrix k hk] using h

/-- Invertibility makes all singular values before the ambient dimension positive. -/
theorem singularValues_pos_of_isUnit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsUnit M) (i : ℕ) (hi : i < n) : 0 < singularValues M i := by
  have hunit := hM.map (Matrix.toLpLinAlgEquiv (n := Fin n) (R := ℂ) 2).toMonoidHom
  have hinj : Function.Injective M.toEuclideanLin :=
    LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hunit)
  have h := M.toEuclideanLin.injective_iff_forall_lt_finrank_singularValues_pos.mp hinj i
  exact h (by simpa using hi)

/-- The single-power trace inequality for positive definite inputs. -/
theorem trace_sandwich_rpow_le_posDef {n : ℕ} (D E : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosDef) (hE : E.PosDef) (p : ℝ) (hp : 1 ≤ p) :
    (CFC.rpow (CFC.sqrt D * E * CFC.sqrt D) p).trace.re ≤
      (CFC.rpow D p * CFC.rpow E p).trace.re := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  let T := CFC.rpow D (p / 2)
  let X := CFC.sqrt D * E * CFC.sqrt D
  let Y := T * CFC.rpow E p * T
  have hSunit : IsUnit (CFC.sqrt D) := (CFC.isUnit_sqrt_iff D hD.posSemidef.nonneg).mpr hD.isUnit
  have hTunit : IsUnit T := by
    simpa only [T, CFC.rpow_eq_pow] using hD.isUnit.cfcRpow (p / 2) hD.posSemidef.nonneg
  have hEpunit : IsUnit (CFC.rpow E p) := by
    simpa only [CFC.rpow_eq_pow] using hE.isUnit.cfcRpow p hE.posSemidef.nonneg
  have hEppos : (CFC.rpow E p).PosDef :=
    (show (0 : Matrix (Fin n) (Fin n) ℂ) ≤ CFC.rpow E p from CFC.rpow_nonneg).posSemidef.posDef_iff_isUnit.mpr hEpunit
  have hSsa : (CFC.sqrt D).conjTranspose = CFC.sqrt D :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)).star_eq
  have hTsa : T.conjTranspose = T := (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg).star_eq
  have hX : X.PosDef := by
    simpa only [hSsa] using
      hE.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hSunit)
  have hY : Y.PosDef := by
    simpa only [hTsa] using
      hEppos.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hTunit)
  have hsum := power_sum_le_of_initial_products (singularValues X) (singularValues Y)
    ((singularValues_antitone X).antitoneOn _) (singularValues_pos_of_isUnit X hX.isUnit)
    (singularValues_pos_of_isUnit Y hY.isUnit) p hp0
    (sandwich_initial_product_le D E hD hE p hp)
  have htraceX : (CFC.rpow X p).trace.re = ∑ i ∈ Finset.range n, singularValues X i ^ p := by
    rw [re_trace_rpow_eq_sum_singular X hX.posSemidef p hp0]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => singularValues X i ^ p) n
  have htraceY : Y.trace.re = ∑ i ∈ Finset.range n, singularValues Y i := by
    have hh := re_trace_rpow_eq_sum_singular Y hY.posSemidef 1 (by norm_num)
    simp only [CFC.rpow_eq_pow, CFC.rpow_one Y hY.posSemidef.nonneg, Real.rpow_one] at hh
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => singularValues Y i) n] at hh
    exact hh
  have hTT : T * T = CFC.rpow D p := by
    simp only [T, CFC.rpow_eq_pow]
    rw [← CFC.rpow_add hD.isUnit]
    congr 1
    ring
  have hcycle : Y.trace = (CFC.rpow D p * CFC.rpow E p).trace := by
    change (T * CFC.rpow E p * T).trace = _
    rw [trace_mul_cycle, hTT]
  change (CFC.rpow X p).trace.re ≤ _
  rw [htraceX, ← hcycle, htraceY]
  exact hsum

/-- The single-power trace inequality, including singular positive semidefinite inputs. -/
theorem trace_sandwich_rpow_le {n : ℕ} (D E : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosSemidef) (hE : E.PosSemidef) (p : ℝ) (hp : 1 ≤ p) :
    (CFC.rpow (CFC.sqrt D * E * CFC.sqrt D) p).trace.re ≤
      (CFC.rpow D p * CFC.rpow E p).trace.re := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let Dt : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => D + t • 1
  let Et : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => E + t • 1
  let Xt : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => CFC.sqrt (Dt t) * Et t * CFC.sqrt (Dt t)
  let X := CFC.sqrt D * E * CFC.sqrt D
  have hDlim := tendsto_positive_regularization D hD
  have hElim := tendsto_positive_regularization E hE
  have hSDlim : Filter.Tendsto (fun t => CFC.sqrt (Dt t)) (𝓝[>] (0 : ℝ)) (𝓝 (CFC.sqrt D)) :=
    (CFC.continuousOn_sqrt D hD.nonneg).tendsto.comp hDlim
  have hElim' : Filter.Tendsto Et (𝓝[>] (0 : ℝ)) (𝓝 E) :=
    (tendsto_nhdsWithin_iff.mp hElim).1
  have hXlim : Filter.Tendsto Xt (𝓝[>] (0 : ℝ)) (𝓝 X) :=
    (hSDlim.mul hElim').mul hSDlim
  have hXpos : 0 ≤ X := conjugate_nonneg_of_nonneg hE.nonneg (CFC.sqrt_nonneg D)
  have hXevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ Xt t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact conjugate_nonneg_of_nonneg (posDef_add_pos_identity E hE ht).posSemidef.nonneg
      (CFC.sqrt_nonneg (Dt t))
  have hXlim' : Filter.Tendsto Xt (𝓝[>] (0 : ℝ)) (𝓝[{A | 0 ≤ A}] X) :=
    tendsto_nhdsWithin_iff.mpr ⟨hXlim, hXevent⟩
  have hpow := continuousOn_matrix_rpow (ι := Fin n) p hp0
  have hL : Filter.Tendsto (fun t => (CFC.rpow (Xt t) p).trace.re)
      (𝓝[>] (0 : ℝ)) (𝓝 (CFC.rpow X p).trace.re) :=
    (continuous_re_trace.tendsto _).comp ((hpow X hXpos).tendsto.comp hXlim')
  have hDp : Filter.Tendsto (fun t => CFC.rpow (Dt t) p) (𝓝[>] (0 : ℝ)) (𝓝 (CFC.rpow D p)) :=
    (hpow D hD.nonneg).tendsto.comp hDlim
  have hEp : Filter.Tendsto (fun t => CFC.rpow (Et t) p) (𝓝[>] (0 : ℝ)) (𝓝 (CFC.rpow E p)) :=
    (hpow E hE.nonneg).tendsto.comp hElim
  have hR := (continuous_re_trace.tendsto (CFC.rpow D p * CFC.rpow E p)).comp (hDp.mul hEp)
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact trace_sandwich_rpow_le_posDef (Dt t) (Et t)
    (posDef_add_pos_identity D hD ht) (posDef_add_pos_identity E hE ht) p hp

end Proof
