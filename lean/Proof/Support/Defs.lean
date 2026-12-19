/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Spectrum

/-! # Linear-map objects used by the imported singular-value support lemmas -/

@[expose] public section
namespace MI02.Support
open scoped InnerProductSpace
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- The Hilbert-space operator norm; separate from the arbitrary target matrix norm. -/
noncomputable def operatorNorm (T : E →ₗ[𝕜] F) : ℝ := ‖T.toContinuousLinearMap‖

/-- The rectangular trace pairing. -/
noncomputable def tracePairing (A B : E →ₗ[𝕜] F) : 𝕜 :=
  (B.adjoint.comp A).trace 𝕜 E

end MI02.Support
