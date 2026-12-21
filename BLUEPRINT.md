# Blueprint

How the Lean proof in `lean/` follows the paper, `paper/preprint.tex`. The statement in `lean/Challenge.lean` was
approved on 15 December 2026 with two docstring fixes the approval asked for, and has not changed since (SHA-256
`e851b0fd…`). Line numbers below are those of the reviewed draft, which both reviews cite; `reviews/revisions/`
keeps it, and the paper's equation, lemma and theorem numbers are the same.

## Target

`Result.main_theorem` is the catalog's assertion: for every natural `n ≥ 1`, every unitarily invariant norm `N` on
complex `n × n` matrices, positive definite `A` and `B`, and real `t ∈ [0, 1]`,
`N (A^t B^(1-t) + B^t A^(1-t)) ≤ N (A + B)`. It is the second sentence of the paper's Theorem 1.

Both definitions are in `Challenge.lean`, which imports only Mathlib:

- `UnitarilyInvariantNorm n` bundles a function `toFun` on complex matrices with nonnegativity, definiteness, the
  triangle inequality, absolute homogeneity over ℂ and invariance under independent left and right unitaries. It
  assumes no normalization, no submultiplicativity and no named family of norms.
- Powers are `CFC.rpow`, Mathlib's continuous functional calculus in the positive semidefinite order: the real power
  of each eigenvalue, with exponent zero giving the identity, as the catalog's positive definite form intends.

The Challenge keeps one deliberate proof hole; `comparator.json` selects the theorem, and `Solution.lean` restates
it, passing the norm's fields to the library. The negative control halves the right-hand side, and Comparator must
reject the changed statement. The README's Verification table records each run.

## Proof route

The Lean follows the paper's order, from its matrix facts to the final chain of Ky Fan sums.

**Matrix facts (§1, lines 55–114).** Weak majorization is characterized by positive parts, and weak majorization of
singular values bounds every unitarily invariant norm. Complex exterior powers, in their wedge basis, give the
product bound (2) and the sandwich-power trace inequality; a nonnegative power series carries it to (3).

**Reduction (§2, lines 116–179).** For `0 < t < 1/2` the rational estimate (5), integrated over the scale `u`, gives
the first comparison of (1) in Ky Fan form, and operator convexity gives the second, `C^(1+r) ≤ (A+B)/2`. The
case `t = 1/2` is proved directly (see Pitfalls), the upper half follows by adjoints, and the endpoints are
equalities. The dilation `U` turns (5) into `s(X) ≺_w λ(d(D))`, and (6)–(7) factor `X = LΨLH`.

**Sign symmetry (§3, lines 181–224).** The polar decomposition of `K` yields a Hermitian unitary `V` with
`VGV = −G` and the congruence (8), and Lemma 2 bounds `tr b(G)(log R + G)` by zero for every odd nondecreasing `b`.

**Scalar convex function (§4, lines 226–306).** `φ` is defined by its derivative (9); its series has nonnegative
coefficients, it matches the weights by (10), and Lemma 3 gives the two scalar estimates (11) and (12).

**All initial sums (§5, lines 308–413).** Lemma 4 compares the raised traces (14); positive parts give (15); signed
domination and summation by parts give every Ky Fan sum of `X`, and so (5).

## Key lemmas

| Paper | Lean file | Declaration | Status |
|---|---|---|---|
| Positive parts and initial sums, §1 | `lean/Proof/WeakMajorization.lean` | `weakMajorization_iff_positiveParts` | proved |
| Every unitarily invariant norm, §1 | `lean/Proof/UnitarilyInvariantNorms.lean` | `norm_le_of_singularValues_weakMajorization` | proved |
| Product bound (2), §1 | `lean/Proof/SingularValueProduct.lean` | `kyFan_mul_le` | proved |
| Exterior powers, §1 (supporting) | `lean/Proof/CompoundMatrices.lean`, `lean/Proof/CompoundSpectral.lean` | `norm_compoundMatrix` | proved |
| Trace comparison (3), §1 | `lean/Proof/TraceComparison.lean`, `lean/Proof/SeriesComparison.lean` | `trace_sandwich_rpow_le`, `trace_sandwich_phi_le` | proved |
| First comparison of (1), `0 < t < 1/2`, §2 | `lean/Proof/PowerIntegralReduction.lean` | `crossed_rpow_kyFan_le` | proved |
| Second comparison of (1), §2 | `lean/Proof/OperatorConvexPower.lean` | `singularValues_rpow_midpoint_le` | proved |
| Lower half assembled, §2 | `lean/Proof/CrossedKyFan.lean` | `crossed_lower_kyFan_le` | proved |
| The case `t = 1/2` (supporting) | `lean/Proof/HalfCrossed.lean` | `crossed_half_kyFan_le` | proved |
| Upper half and endpoints, §2 | `lean/Proof/PowerReduction.lean` | `crossed_norm_le_of_lowerHalf` | proved |
| Dilation and (5), §2 | `lean/Proof/DoubledDilation.lean`, `lean/Proof/PolarSupport.lean` | `crossed_rational_kyFan_le` | proved |
| Normal form (6)–(7), §2 | `lean/Proof/NormalizedProduct.lean` | `normalized_product_eq_of_posSemidef` | proved |
| Sign symmetry (8), §3 | `lean/Proof/SignCayley.lean` | `exists_normalized_polar_sign` | proved |
| Lemma 2 | `lean/Proof/LogTraceInequality.lean` | `log_trace_nonpos` | proved |
| The series of `φ`, (9)–(10), §4 | `lean/Proof/ScalarConvexFunction.lean`, `lean/Proof/ScalarSeries.lean` | `phi_hasSum_powers` | proved |
| Lemma 3 | `lean/Proof/ScalarEstimates.lean` | `scalar_plus`, `scalar_minus` | proved |
| Lemma 4 | `lean/Proof/RaisedMatrix.lean` | `raised_trace_le`, `normal_raised_trace_le` | proved |
| Positive parts (15), §5 | `lean/Proof/PositivePartMajorization.lean` | `phi_singularValues_weakMajorization` | proved |
| Signed domination, §5 | `lean/Proof/SignedDomination.lean` | `kyFan_le_of_signed_domination` | proved |
| The final chain, §5 | `lean/Proof/RationalMajorization.lean` | `rational_kyFan_le` | proved |
| Theorem 1, the norm inequality | `lean/Proof/Main.lean` | `Proof.main_theorem` | proved |
| The statement | `lean/Challenge.lean`, restated in `lean/Solution.lean` | `Result.main_theorem` | proved |
| Shared definitions | `lean/Proof/Defs.lean` | `weakMajorization`, `positivePartSum`, `singularValues`, `kyFan` | |
| Singular values (supporting) | `lean/Proof/Support/` | adapted from `lean-schatten-norms`; see its README | proved |

The other files under `lean/Proof/` supply the facts these lemmas use: spectral functions as finite sums of
projections (`SpectralIntegral`), the logarithm's resolvent integral and its derivative along the path `R_s`
(`LogMatrixIntegral`, `LogDerivative`), the scalar cutoffs and their traces (`ScalarCutoffs`, `TraceCutoffs`),
eigenvalues in decreasing order padded by zero (`SortedSpectrum`) and the regularization of singular inputs
(`PositiveApproximation`).

## Pitfalls

Each is handled in the files above.

- At `t = 1/2` the paper uses continuity. The Lean argues directly: with `P = A^(1/2)` and `Q = B^(1/2)`,
  `A + B ∓ (PQ + QP) = (P ∓ Q)^2`, so `−(A+B) ≤ PQ + QP ≤ A+B`, and signed domination bounds every Ky Fan sum.
- The paper integrates matrices against `c_r u^(r−1) du`. The Lean uses Mathlib's measures for `x^r` and
  `x^(1+r)` (`rpowIntegrand₀₁`, `rpowIntegrand₁₂`), whose integrands are `x/(u+x)` and `x^2/(u+x)` up to constant
  factors, and integrates only real linear functionals of finite spectral sums, so no matrix-valued integral occurs.
- Mathlib's exterior-power inner product is real only, so complex exterior powers are built in matrix coordinates.
- The series in (3) converges only on `[0, 1/2)`, so `trace_sandwich_phi_le` assumes `‖D‖ ‖E‖ < 1/2`. These internal
  operator norms do not restrict the unitarily invariant norm of the statement.
- The weight `b` in Lemma 4's proof is discontinuous; the functional calculus on a finite spectrum takes any
  function, and Lemma 2 is proved for every odd nondecreasing `b`.
- `D` may be singular: the normalization keeps positive semidefinite `D`, and the trace comparison passes to zero
  eigenvalues by regularization.
- `d(UU*)` and `d(U*U)` share only their nonzero eigenvalues; decreasing lists are padded with zeros.
- `Main.main_theorem` does not use `hn`; its signature follows the catalog's `n ≥ 1`. The build prints style
  warnings (lines over 100 characters, unused variables) and the Challenge's deliberate `sorry`; none is an error.
- The weak majorizations of (1), as stated for every `t`, and the extension to positive semidefinite inputs are not
  formalized.

## Code mapping

    lean/Challenge.lean        the statement, Mathlib only
            │ restated word for word by
    lean/Solution.lean ──► Main.lean: main_theorem
                               ├─ PowerReduction ──► UnitarilyInvariantNorms   upper half, endpoints, every norm
                               ├─ HalfCrossed ──► SignedDomination              t = 1/2
                               └─ CrossedKyFan ──► PowerIntegralReduction       0 < t < 1/2
                                    ├─ OperatorConvexPower                      C^(1+r) ≤ (A+B)/2
                                    └─ DoubledDilation ──► RationalMajorization (5)
                                         ├─ SignedDomination
                                         └─ PositivePartMajorization            (15)
                                              ├─ TraceCutoffs
                                              └─ RaisedMatrix                   Lemma 4
                                                   ├─ LogTraceInequality ──► SignCayley ──► NormalizedProduct
                                                   │                         Lemma 2, (8), (6)–(7)
                                                   ├─ ScalarEstimates           Lemma 3
                                                   └─ SeriesComparison          (3)

An arrow means "imports, directly or through other files". Every file under `lean/Proof/` is reached from
`Main.lean`.

`lean/Proof/` holds 78 files, 11 of them in `Support/`. The boundary check prints the axioms of
`Result.main_theorem`: only `propext`, `Classical.choice` and `Quot.sound`.
