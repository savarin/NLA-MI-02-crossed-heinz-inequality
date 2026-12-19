# Singular-value support

Local adaptations of Apache-2.0 support proofs from `lean-schatten-norms`, an unpublished Lean library by
Ezzeri Esa.
`origin.json` pins the inspected source commit and file contents, and lists the adaptations.
All copied declarations are reconstructed in this repository against the same Mathlib pin.
There is no Lake dependency on the donor repository and no network access is needed.

These files prove known finite-dimensional singular-value facts, including the Ky Fan product bound.
Their internal operator norm does not restrict the arbitrary unitarily invariant norm in MI-02.
No Schatten-p norm definitions or theorem assumptions are imported into the target.
The donor's reported independent-checker results do not constitute a replay of this adaptation.

`SingularBases.lean` and `KyFanVariational.lean` are new MI-02 support proofs, built on these lemmas.
