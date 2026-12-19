/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

-- Adapted from local lean-schatten-norms; source pins and changes: origin.json.
public import Proof.Support.Defs

/-! # Eigenvalue monotonicity from a finite-dimensional flag intersection -/

@[expose] public section
namespace MI02.Support
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

variable {ι : Type*} [Fintype ι]

theorem re_inner_apply_eigenbasis (A : E →ₗ[𝕜] E) (hA : A.IsSymmetric)
    (e : OrthonormalBasis ι 𝕜 E) (a : ι → ℝ)
    (he : ∀ i, A (e i) = (a i : 𝕜) • e i) (x : E) :
    RCLike.re (inner 𝕜 x (A x)) = ∑ i, a i * ‖inner 𝕜 (e i) x‖ ^ 2 := by
  rw [← e.sum_inner_mul_inner x (A x), map_sum]
  apply Fintype.sum_congr
  intro i
  rw [← hA (e i) x, he i, inner_smul_left, RCLike.conj_ofReal,
    ← inner_conj_symm x (e i), mul_left_comm, RCLike.conj_mul]
  simp

theorem exists_flag_vector {n k : ℕ} (hk : k < n)
    (e f : OrthonormalBasis (Fin n) 𝕜 E) :
    ∃ x : E, x ≠ 0 ∧ (∀ i : Fin n, k < i.val → inner 𝕜 (e i) x = 0) ∧
      ∀ i : Fin n, i.val < k → inner 𝕜 (f i) x = 0 := by
  classical
  let jmap : Fin (k + 1) → Fin n := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hk)⟩
  have hj : Function.Injective jmap := by
    intro a b h
    apply Fin.ext
    exact congrArg (fun z : Fin n ↦ z.val) h
  let v : Fin (k + 1) → E := fun j ↦ e (jmap j)
  let U : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range v)
  have hdim : Module.finrank 𝕜 U = k + 1 := by
    simpa [U, v, Function.comp_def] using (finrank_span_eq_card (e.orthonormal.comp jmap hj).linearIndependent)
  let R : U →ₗ[𝕜] (Fin k → 𝕜) := LinearMap.pi fun j ↦
    (f.toBasis.coord ⟨j.val, lt_trans j.isLt hk⟩).comp U.subtype
  have hR : ¬Function.Injective R := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    have : k + 1 ≤ k := by simpa [hdim] using hle
    omega
  have hker : R.ker ≠ ⊥ := by
    intro hz
    exact hR (LinearMap.ker_eq_bot.mp hz)
  obtain ⟨x, hxR, hx0⟩ := R.ker.ne_bot_iff.mp hker
  have hx0' : (x : E) ≠ 0 := by
    intro h
    exact hx0 (Subtype.ext h)
  refine ⟨x, hx0', ?_, ?_⟩
  · intro i hi
    have hUi : U ≤ (e.toBasis.coord i).ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨j, rfl⟩
      have hij : i ≠ jmap j := by
        intro h
        have hvals := congrArg Fin.val h
        have hjk := j.isLt
        dsimp [jmap] at hvals
        omega
      change e.toBasis.repr (e (jmap j)) i = 0
      rw [e.coe_toBasis_repr_apply, e.repr_apply_apply]
      exact e.orthonormal.inner_eq_zero hij
    have h := hUi x.property
    simpa only [LinearMap.mem_ker, Module.Basis.coord_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply] using h
  · intro i hi
    have h := congrFun (LinearMap.mem_ker.mp hxR) ⟨i.val, hi⟩
    change f.toBasis.coord i x = 0 at h
    simpa only [Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply] using h

theorem eigenvalues_mono_of_quadratic_le (S T : E →ₗ[𝕜] E)
    (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hST : ∀ x, RCLike.re (inner 𝕜 x (S x)) ≤ RCLike.re (inner 𝕜 x (T x)))
    (k : Fin (Module.finrank 𝕜 E)) : hS.eigenvalues rfl k ≤ hT.eigenvalues rfl k := by
  let e := hS.eigenvectorBasis rfl
  let f := hT.eigenvectorBasis rfl
  obtain ⟨x, hx0, hxS, hxT⟩ := exists_flag_vector k.isLt e f
  have hSlow : hS.eigenvalues rfl k * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (S x)) := by
    rw [re_inner_apply_eigenbasis S hS e (hS.eigenvalues rfl) (hS.apply_eigenvectorBasis rfl),
      ← e.sum_sq_norm_inner_right x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone rfl hi) (sq_nonneg _)
    · rw [hxS i (lt_of_not_ge hi)]
      simp
  have hTup : RCLike.re (inner 𝕜 x (T x)) ≤ hT.eigenvalues rfl k * ‖x‖ ^ 2 := by
    rw [re_inner_apply_eigenbasis T hT f (hT.eigenvalues rfl) (hT.apply_eigenvectorBasis rfl),
      ← f.sum_sq_norm_inner_right x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : k ≤ i
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone rfl hi) (sq_nonneg _)
    · rw [hxT i (lt_of_not_ge hi)]
      simp
  exact le_of_mul_le_mul_right (hSlow.trans ((hST x).trans hTup))
    (sq_pos_of_pos (norm_pos_iff.mpr hx0))

end MI02.Support
