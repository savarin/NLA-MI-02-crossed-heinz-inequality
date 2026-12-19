/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CompoundMatrices
public import Proof.MatrixFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Proof.SingularValueDecomposition
public import Proof.SingularValueBasics
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Operator norms and positivity of complex compound matrices -/

@[expose] public section

namespace Proof

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

/-- An increasing injection of finite ordinals cannot lower an ordinal's natural value. -/
theorem orderEmbedding_fin_val_le {k n : ℕ} (e : Fin k ↪o Fin n) (i : Fin k) :
    i.val ≤ (e i).val := by
  have h : ∀ j : ℕ, ∀ hj : j < k, j ≤ (e ⟨j, hj⟩).val := by
    intro j
    induction j with
    | zero => intro hj; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj' : j < k := Nat.lt_of_succ_lt hj
      have hlt : (e ⟨j, hj'⟩).val < (e ⟨j + 1, hj⟩).val := e.strictMono (by simp)
      exact Nat.succ_le_of_lt ((ih hj').trans_lt hlt)
  exact h i.val i.isLt

/-- Every subset product of a decreasing nonnegative list is bounded by the leading product. -/
theorem subset_product_le_leading {k n : ℕ} (a : ℕ → ℝ) (ha : Antitone a)
    (ha₀ : ∀ i, 0 ≤ a i) (s : Set.powersetCard (Fin n) k) :
    (∏ i : Fin k, a (Set.powersetCard.ofFinEmbEquiv.symm s i).val) ≤
      ∏ i : Fin k, a i.val := by
  apply Finset.prod_le_prod₀
  · intro i _; exact ha₀ _
  · intro i _; exact ha (orderEmbedding_fin_val_le _ i)

/-- The operator norm of the compound is the product of the first `k` singular values. -/
theorem norm_compoundMatrix {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖compoundMatrix k M‖ = ∏ i : Fin k, singularValues M i.val := by
  obtain ⟨U, V, hM⟩ := exists_unitary_svd M
  let CU : unitary (Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℂ) :=
    ⟨compoundMatrix k U, compoundMatrix_mem_unitary k U⟩
  let CV : unitary (Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℂ) :=
    ⟨compoundMatrix k V, compoundMatrix_mem_unitary k V⟩
  let d : Set.powersetCard (Fin n) k → ℂ := fun s =>
    ∏ i : Fin k, (singularValues M (Set.powersetCard.ofFinEmbEquiv.symm s i).val : ℂ)
  have hnorm : ‖compoundMatrix k M‖ = ‖d‖ := by
    rw [hM]
    change ‖compoundMatrix k
      ((U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i : Fin n => (singularValues M i : ℂ)) *
        (V : Matrix (Fin n) (Fin n) ℂ).conjTranspose)‖ = _
    rw [compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_conjTranspose,
      compoundMatrix_diagonal]
    change ‖(CU : Matrix _ _ ℂ) * diagonal d * ((star CV : unitary _) : Matrix _ _ ℂ)‖ = _
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rw [hnorm]
  have hd (s : Set.powersetCard (Fin n) k) :
      ‖d s‖ = ∏ i : Fin k, singularValues M (Set.powersetCard.ofFinEmbEquiv.symm s i).val := by
    simp only [d, norm_prod, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (singularValues_nonneg M _)]
  have hbound : 0 ≤ ∏ i : Fin k, singularValues M i.val :=
    Finset.prod_nonneg (fun i _ => singularValues_nonneg M _)
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg hbound).mpr
    intro s
    rw [hd]
    exact subset_product_le_leading _ (singularValues_antitone M) (singularValues_nonneg M) s
  · let e : Fin k ↪o Fin n := Fin.castLEOrderEmb hk
    let s := Set.powersetCard.ofFinEmbEquiv e
    have heq : ‖d s‖ = ∏ i : Fin k, singularValues M i.val := by
      rw [hd]
      simp only [s, Equiv.symm_apply_apply]
      rfl
    rw [← heq]
    exact norm_le_pi_norm d s

/-- Positivity is preserved by the complex compound representation. -/
theorem compoundMatrix_posSemidef {n : ℕ} (k : ℕ) (D : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosSemidef) : (compoundMatrix k D).PosSemidef := by
  have hs := hD.isHermitian.spectral_theorem
  rw [hs, Unitary.conjStarAlgAut_apply]
  change (compoundMatrix k ((hD.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    diagonal (fun i => (hD.isHermitian.eigenvalues i : ℂ)) *
    (hD.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).conjTranspose)).PosSemidef
  rw [compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_conjTranspose,
    compoundMatrix_diagonal]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro s
  apply Finset.prod_nonneg
  intro i _
  exact Complex.zero_le_real.mpr (hD.eigenvalues_nonneg _)

/-- Complex compounding commutes with nonnegative real spectral powers. -/
theorem compoundMatrix_rpow {n : ℕ} (k : ℕ) (D : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosSemidef) (p : ℝ) (hp : 0 ≤ p) :
    compoundMatrix k (CFC.rpow D p) = CFC.rpow (compoundMatrix k D) p := by
  let U := hD.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := hD.isHermitian.eigenvalues
  let e : Set.powersetCard (Fin n) k → ℝ := fun s =>
    ∏ i : Fin k, d (Set.powersetCard.ofFinEmbEquiv.symm s i)
  let CU : unitary (Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℂ) :=
    ⟨compoundMatrix k U, compoundMatrix_mem_unitary k U⟩
  have hd : ∀ i, 0 ≤ d i := hD.eigenvalues_nonneg
  have he : ∀ s, 0 ≤ e s := fun s => Finset.prod_nonneg (fun i _ => hd _)
  have hdiag : (diagonal (fun i => (d i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hd i))
  have hDspec : D = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => (d i : ℂ)) * star (U : Matrix (Fin n) (Fin n) ℂ) :=
    hD.isHermitian.spectral_theorem
  have hDp : CFC.rpow D p = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => ((d i ^ p : ℝ) : ℂ)) * star (U : Matrix (Fin n) (Fin n) ℂ) := by
    calc
      _ = CFC.rpow ((U : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i => (d i : ℂ)) * star (U : Matrix (Fin n) (Fin n) ℂ)) p :=
          congrArg (fun X => CFC.rpow X p) hDspec
      _ = _ := by rw [rpow_unitary_conjugate U _ hdiag p hp, rpow_real_diagonal d hd p hp]
  have hCspec : compoundMatrix k D = (CU : Matrix _ _ ℂ) *
      diagonal (fun s => (e s : ℂ)) * star (CU : Matrix _ _ ℂ) := by
    rw [hDspec]
    change compoundMatrix k ((U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => (d i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose) = _
    rw [compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_conjTranspose,
      compoundMatrix_diagonal]
    simp only [e, Complex.ofReal_prod]
    rfl
  rw [hDp, hCspec, rpow_unitary_conjugate CU _
    (Matrix.PosSemidef.diagonal (fun s => Complex.zero_le_real.mpr (he s))) p hp,
    rpow_real_diagonal e he p hp]
  change compoundMatrix k ((U : Matrix (Fin n) (Fin n) ℂ) *
    diagonal (fun i => ((d i ^ p : ℝ) : ℂ)) *
    (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose) = _
  rw [compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_conjTranspose,
    compoundMatrix_diagonal]
  congr 2
  ext s
  simp only [e, ← Real.finsetProd_rpow _ _ (fun i _ => hd _) p, Complex.ofReal_prod]

/-- Invertibility is preserved on every exterior power, including zero dimension. -/
theorem compoundMatrix_isUnit {n : ℕ} (k : ℕ) (D : Matrix (Fin n) (Fin n) ℂ)
    (hD : IsUnit D) : IsUnit (compoundMatrix k D) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hD
  refine ⟨⟨compoundMatrix k D, compoundMatrix k D⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← compoundMatrix_mul, Matrix.mul_nonsing_inv _ hd, compoundMatrix_one]
  · rw [← compoundMatrix_mul, Matrix.nonsing_inv_mul _ hd, compoundMatrix_one]

/-- A positive definite input gives a positive definite compound matrix. -/
theorem compoundMatrix_posDef {n : ℕ} (k : ℕ) (D : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosDef) : (compoundMatrix k D).PosDef :=
  (compoundMatrix_posSemidef k D hD.posSemidef).posDef_iff_isUnit.mpr
    (compoundMatrix_isUnit k D hD.isUnit)

/-- Complex compounding preserves the positive square root. -/
theorem compoundMatrix_sqrt {n : ℕ} (k : ℕ) (D : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.PosSemidef) : compoundMatrix k (CFC.sqrt D) = CFC.sqrt (compoundMatrix k D) := by
  simp only [CFC.sqrt_eq_rpow]
  simpa only [CFC.rpow_eq_pow] using compoundMatrix_rpow k D hD (1 / 2) (by norm_num)

end
end Proof
