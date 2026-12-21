# NLA-MI-02: Bourin's crossed-Heinz inequality

Let A and B be positive definite complex matrices of the same order n ≥ 1, and let 0 ≤ t ≤ 1. Then
‖A^t B^(1−t) + B^t A^(1−t)‖ ≤ ‖A + B‖ for every unitarily invariant norm ‖·‖, that is, every norm that left and
right unitary factors leave unchanged. For numbers this is the weighted mean inequality: A = 4, B = 1 and t = 1/2
give 2 + 2 = 4 on the left and 5 on the right; the difficulty is that matrices need not commute. This answers problem MI-02 of OpenProblemsInNLA, Bourin's
crossed-Heinz question; earlier proofs covered 1/4 ≤ t ≤ 3/4, the operator and Frobenius norms, and 2 × 2 matrices,
and a preprint by Tian and Xu (arXiv:2611.35532, 26 November 2026) gives a separate proof for positive
semidefinite inputs and every 0 < t < 1.

## Status

| Part | State |
|---|---|
| Paper | final, 7 pages (`paper/preprint.tex`, SHA-256 `37c54cfd…`). No human review. AI checks only; the last read `059646ea…`, and reviews/ lists every change since: [reviews/](reviews/README.md) |
| Lean statement, `lean/Challenge.lean` | one theorem; imports only Mathlib; the boundary check passes |
| Lean proof | proved, using only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each paper step |

| Paper | Lean file | Proof |
|---|---|---|
| Lemma 2, logarithmic trace inequality | `lean/Proof/LogTraceInequality.lean` | proved |
| Lemma 3, two scalar estimates | `lean/Proof/ScalarEstimates.lean` | proved |
| Lemma 4, raised trace inequality | `lean/Proof/RaisedMatrix.lean` | proved |
| Theorem 1, the weak majorizations for every t, and semidefinite inputs | none | paper only |
| Theorem 1, the norm inequality | `lean/Solution.lean`, proved in `lean/Proof/Main.lean` | proved |

Supporting facts have files of their own, listed in [BLUEPRINT.md](BLUEPRINT.md). The paper proves more than the
Lean states: the Lean proves both weak majorizations in Ky Fan form for 0 < t < 1/2 on the way, but checks only the
norm inequality, for positive definite inputs as the catalog asks.

## Main results

Stated in [lean/Challenge.lean](lean/Challenge.lean), namespace `Result`; one line for each theorem Comparator checks.

- `main_theorem`: for every `n ≥ 1`, every `N : UnitarilyInvariantNorm n`, positive definite complex `A` and `B`
  and `t ∈ [0, 1]`, `N.toFun (A^t * B^(1-t) + B^t * A^(1-t)) ≤ N.toFun (A + B)`, with the powers `CFC.rpow`.

`UnitarilyInvariantNorm n` is any function on complex n × n matrices that is nonnegative, zero only at zero,
subadditive, absolutely homogeneous and unchanged by independent left and right unitary factors; nothing else, such
as normalization or submultiplicativity, is assumed. `CFC.rpow` takes the real power of each eigenvalue.

## How to check it

`lean/Challenge.lean` is the only file to trust: 22 lines of Lean code (63 with comments) that define a unitarily
invariant norm and state the theorem. Everything else is checked by machine:

    lake exe cache get && lake build         # the project after the Mathlib cache
    uv run scripts/check_boundary.py         # the one target, imports and axioms
    bash scripts/run_comparator.sh           # Comparator with NanoDa; Linux, or LOCAL=1 on macOS
    bash scripts/negative_control.sh         # must reject N.toFun (A + B) halved on the right

Further checks, each described in its README: [scripts/checks/](scripts/checks/README.md).

## Verification

Each check on record, with its revision and date; full records in [verification/](verification/).

| Revision | Toolchain | Build | Boundary check | Comparator | Negative control | Date |
|---|---|---|---|---|---|---|
| e33bb36 | v4.37.0-rc1 | 6,963 jobs, 43 s; peak 4.5 GiB | passed; only the three standard axioms | Lean kernel and NanoDa: passed, 104 s; peak 3.6 GiB | baseline accepted; the right side halved rejected, 176 s | 2026-12-19 |

No Lean source, Lake file, toolchain, Comparator configuration or check script has changed since e33bb36, so its runs
cover every later commit.

## Novelty and audience

Before this proof the catalog listed MI-02 as partially resolved; it was submitted to the catalog on 20 December
2026 (pull request #471).
GPT 6.3 Astra constructs the proof. GPT 6.1 Sol checks it line by line. GPT 6.1 Sol and Claude Opus 5.5 formalize it
in Lean. The author directs the research, verification and exposition. The proof has not been examined in depth by
human experts; the novelty of its ideas has not been established. It has been checked by AI agents; see
[reviews/](reviews/README.md).
The paper is for readers who know singular values, weak majorization, exterior powers and the polar decomposition.

## License

Apache-2.0; see [LICENSE](LICENSE). `lean/Proof/Support/` adapts files of `lean-schatten-norms`, an unpublished Lean
library by the same author, at commit `4b373cb`, also Apache-2.0; its notices are kept, and
[its README](lean/Proof/Support/README.md) and `origin.json` record the source files and every change.
