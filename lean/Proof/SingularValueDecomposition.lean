/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Proof.Support.SingularBases

/-! # A unitary singular-value decomposition for all complex square matrices -/

@[expose] public section

namespace Proof

open Matrix
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

/-- A unitary matrix whose columns are an orthonormal basis. -/
noncomputable def basisMatrix
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩

/-- The columns of `basisMatrix b` are the vectors of `b`. -/
theorem basisMatrix_apply
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (i j : Fin n) :
    (basisMatrix b : Matrix (Fin n) (Fin n) ℂ) i j = (b j).ofLp i := by
  simp [basisMatrix, Module.Basis.toMatrix_apply]

/-- Full left and right singular bases, retaining zero singular values. -/
theorem exists_singularBases (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (bL bR : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))),
      ∀ i : Fin n, M.toEuclideanLin (bR i) = (singularValues M i : ℂ) • bL i := by
  let T := M.toEuclideanLin
  obtain ⟨b, hb⟩ := MI02.Support.exists_singularLeft_basis T
  let e : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) ≃ Fin n :=
    finCongr (by simp)
  refine ⟨b.reindex e, (MI02.Support.singularRight T).reindex e, ?_⟩
  intro i
  simpa [OrthonormalBasis.reindex_apply, singularValues, T, e] using hb (e.symm i)

/-- A singular-value decomposition with independent left and right unitary factors. -/
theorem exists_unitary_svd (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      M = (U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i : Fin n => (singularValues M i : ℂ)) *
        star (V : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨bL, bR, hb⟩ := exists_singularBases M
  let U := basisMatrix bL
  let V := basisMatrix bR
  refine ⟨U, V, ?_⟩
  have hprod : M * (V : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i : Fin n => (singularValues M i : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply]
    have h := congrArg (fun x : EuclideanSpace ℂ (Fin n) => x.ofLp i) (hb j)
    simpa [U, V, basisMatrix_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_smul, mul_comm] using h
  have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ =>
    X * star (V : Matrix (Fin n) (Fin n) ℂ)) hprod
  have hV : (V : Matrix (Fin n) (Fin n) ℂ) * star (V : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem V.property
  simpa only [Matrix.mul_assoc, hV, Matrix.mul_one] using h

/-- Every unitarily invariant norm depends only on the singular-value diagonal. -/
theorem norm_eq_singularDiagonal (M : Matrix (Fin n) (Fin n) ℂ)
    (N : Matrix (Fin n) (Fin n) ℂ → ℝ) (hN : IsUnitarilyInvariantNorm N) :
    N M = N (Matrix.diagonal (fun i : Fin n => (singularValues M i : ℂ))) := by
  obtain ⟨U, V, hM⟩ := exists_unitary_svd M
  calc
    N M = N ((U : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i : Fin n => (singularValues M i : ℂ)) *
      star (V : Matrix (Fin n) (Fin n) ℂ)) := congrArg N hM
    _ = _ := hN.unitary_invariant U (star V) _

end Proof
