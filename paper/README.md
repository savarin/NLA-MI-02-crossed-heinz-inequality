# Paper

*A crossed power inequality for all unitarily invariant norms*

A preprint dated 24 December 2026, not peer reviewed: [preprint.pdf](preprint.pdf), 7 pages.
[BLUEPRINT.md](../BLUEPRINT.md) maps each step to its Lean file.

## Highlights

- **The question and answer.** Bourin asked whether ‖AᵗB¹⁻ᵗ + BᵗA¹⁻ᵗ‖ ≤ ‖A + B‖ for positive definite matrices A
  and B of the same order, every 0 ≤ t ≤ 1 and every unitarily invariant norm; the paper proves it (the abstract).
- **The angle.** The paper proves more: each sum of the k largest singular values of (AᵗB¹⁻ᵗ + BᵗA¹⁻ᵗ)/2 is at
  most the same sum for the eigenvalues of the power mean ((A^q + B^q)/2)^(1/q), q = max(t, 1 − t) ("The result").
  It reduces this to a rational inequality, settled by a sign symmetry of a logarithm and a convex function with a
  prescribed derivative (Sections 2–5).
- **Checked on paper only.** Lean checks the norm inequality for positive definite inputs, every 0 ≤ t ≤ 1 and
  every unitarily invariant norm, and the majorizations for 0 < t < 1/2. Their statement for every t, and the
  extension to positive semidefinite inputs for 0 < t < 1, are proved on paper only ("What Lean checks").

## Contents

- The question
- The result
- **1** Matrix facts
- **2** Reduction to a rational inequality
- **3** The sign symmetry
- **4** A scalar convex function
- **5** From traces to all initial sums
- AI disclosure

## Files

| File | What it is |
|---|---|
| [preprint.pdf](preprint.pdf) | the paper, 7 pages |
| [preprint.tex](preprint.tex) | its source, SHA-256 `b488f473…` |
| [refs.bib](refs.bib) | the references |
| [style.sty](style.sty) | the style shared by papers made from the template |

Build the PDF here with `latexmk -pdf preprint.tex`.

## Checks

Who checked this paper, what each audit read, and what changed since: [reviews/](../reviews/README.md).
