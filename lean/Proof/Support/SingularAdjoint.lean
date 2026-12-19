/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

-- Adapted from local lean-schatten-norms; source pins and changes: origin.json.
public import Proof.Support.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.List.GetD

/-! # Adjoint invariance of the whole singular-value sequence -/

@[expose] public section
namespace MI02.Support
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem gram_charpoly_roots_padded (T : E →ₗ[𝕜] F) :
    Module.finrank 𝕜 F • ({0} : Multiset 𝕜) + (T.adjoint.comp T).charpoly.roots =
      Module.finrank 𝕜 E • ({0} : Multiset 𝕜) + (T.comp T.adjoint).charpoly.roots := by
  classical
  let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let f := T.isSymmetric_self_comp_adjoint.eigenvectorBasis rfl
  open Polynomial in
    have hchar : X ^ Module.finrank 𝕜 F * (T.adjoint.comp T).charpoly =
        X ^ Module.finrank 𝕜 E * (T.comp T.adjoint).charpoly := by
      rw [← LinearMap.charpoly_toMatrix (T.adjoint.comp T) e.toBasis,
        ← LinearMap.charpoly_toMatrix (T.comp T.adjoint) f.toBasis,
        LinearMap.toMatrix_comp e.toBasis f.toBasis e.toBasis,
        LinearMap.toMatrix_comp f.toBasis e.toBasis f.toBasis]
      simpa using Matrix.charpoly_mul_comm' (LinearMap.toMatrix f.toBasis e.toBasis T.adjoint)
        (LinearMap.toMatrix e.toBasis f.toBasis T)
  have hroots := congrArg Polynomial.roots hchar
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (LinearMap.charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (LinearMap.charpoly_monic _).ne_zero),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hroots
  exact hroots

noncomputable def singularList (T : E →ₗ[𝕜] F) : List ℝ :=
  List.ofFn (fun i : Fin (Module.finrank 𝕜 E) ↦ T.singularValues i)

theorem gram_roots_map_sqrt (T : E →ₗ[𝕜] F) :
    (T.adjoint.comp T).charpoly.roots.map (fun z ↦ Real.sqrt (RCLike.re z)) =
      (singularList T : Multiset ℝ) := by
  rw [T.isSymmetric_adjoint_comp_self.roots_charpoly_eq_eigenvalues rfl]
  simp [singularList, Multiset.map_map, Function.comp_def, ← T.singularValues_fin rfl]

theorem sorted_singularList_pad (T : E →ₗ[𝕜] F) (k : ℕ) :
    (singularList T ++ List.replicate k 0).SortedGE := by
  rw [List.sortedGE_append]
  refine ⟨?_, ?_, ?_⟩
  · have ha : Antitone (fun i : Fin (Module.finrank 𝕜 E) ↦ T.singularValues i) :=
      fun _ _ h ↦ T.singularValues_antitone h
    exact ha.sortedGE_ofFn
  · simp [List.sortedGE_iff_pairwise]
  · intro x hx y hy
    simp only [List.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩
    simp only [singularList, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact T.singularValues_nonneg i

theorem singularList_pad_getD (T : E →ₗ[𝕜] F) (k i : ℕ) :
    (singularList T ++ List.replicate k 0).getD i 0 = T.singularValues i := by
  by_cases hi : i < Module.finrank 𝕜 E
  · rw [List.getD_append _ _ _ _ (by simpa [singularList] using hi),
      List.getD_eq_getElem _ _ (by simpa [singularList] using hi)]
    simp [singularList]
  · have hi' : Module.finrank 𝕜 E ≤ i := Nat.le_of_not_gt hi
    rw [List.getD_append_right _ _ _ _ (by simpa [singularList] using hi')]
    rw [T.singularValues_of_finrank_le hi']
    simp [List.getD_eq_getElem?_getD]

theorem singularValues_adjoint (T : E →ₗ[𝕜] F) : T.adjoint.singularValues = T.singularValues := by
  have hr := gram_charpoly_roots_padded T
  have hh := congrArg (fun s : Multiset 𝕜 ↦ s.map (fun z ↦ Real.sqrt (RCLike.re z))) hr
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton,
    RCLike.zero_re, Real.sqrt_zero] at hh
  have hK := gram_roots_map_sqrt T.adjoint
  simp only [LinearMap.adjoint_adjoint] at hK
  rw [gram_roots_map_sqrt T, hK] at hh
  have hp : (singularList T ++ List.replicate (Module.finrank 𝕜 F) 0).Perm
      (singularList T.adjoint ++ List.replicate (Module.finrank 𝕜 E) 0) := by
    rw [← Multiset.coe_eq_coe]
    change (singularList T : Multiset ℝ) + (List.replicate (Module.finrank 𝕜 F) (0 : ℝ) : Multiset ℝ) =
      (singularList T.adjoint : Multiset ℝ) + (List.replicate (Module.finrank 𝕜 E) (0 : ℝ) : Multiset ℝ)
    simpa only [Multiset.coe_replicate, Multiset.nsmul_singleton, add_comm] using hh
  have he := List.Perm.eq_of_sortedGE (sorted_singularList_pad T _) (sorted_singularList_pad T.adjoint _) hp
  ext i
  have hi := congrArg (fun l : List ℝ ↦ l.getD i 0) he
  simpa only [singularList_pad_getD] using hi.symm

end MI02.Support
