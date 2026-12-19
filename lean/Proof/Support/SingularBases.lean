/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Support.SingularSystem

/-! # Full singular bases for square linear maps, including singular maps -/

@[expose] public section

namespace MI02.Support

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Complete the nonzero left singular vectors to a basis, retaining their indices. -/
theorem exists_singularLeft_basis (T : E →ₗ[𝕜] E) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      ∀ i, T (singularRight T i) = (T.singularValues i : 𝕜) • b i := by
  classical
  let s : Set (Fin (Module.finrank 𝕜 E)) := {i | T.singularValues i ≠ 0}
  have ho : Orthonormal 𝕜 (s.domRestrict (singularLeft T)) := by
    constructor
    · intro i
      exact norm_singularLeft T i.val i.property
    · intro i j hij
      exact singularLeft_inner_eq_zero T (fun h => hij (Subtype.ext h))
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b, ?_⟩
  intro i
  by_cases hi : T.singularValues i = 0
  · rw [apply_singularRight, hi]
    simp
  · rw [apply_singularRight, hb i hi]

end MI02.Support
