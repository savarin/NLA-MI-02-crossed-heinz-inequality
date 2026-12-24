# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the argument;
this folder is the answer. Each file name gives the date, AI or human, and the kind of check:
`2026-12-13-ai-reader-test-1.md`.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Referee](2026-12-14-ai-referee.md), 12-14 | the 6-page draft `MI-02.tex` (`059646ea…`) and the question (`059fe50c…`) | correct: the whole catalog inequality, with both weak majorizations; no gap |
| [Mathematics check](2026-12-15-ai-mathematics-check.md), 12-15 | the same draft (`059646ea…`) and the catalog's MI-02 page (`5769cf6d…`) | correct: the five steps its brief named and Lemma 3 over its whole range |

GPT 6.1 Sol, a fresh reader given only the question and the draft, read the draft line by line and found no gap;
its derivations are in [2026-12-14-ai-referee/](2026-12-14-ai-referee/). A separate, fresh GPT 6.1 Sol session then
re-derived five steps:
the reduction (lines 127–145), the dilation and normal form (147–179), the sign symmetry with Lemma 2 (181–224),
the trace comparison with Lemma 4 (87–114, 308–361) and the final chain (363–413), and checked Lemma 3 exactly over
its whole range. It wrote its verdict before reading the first review; `independent-verdict.json` in
[its folder](2026-12-15-ai-mathematics-check/) records the time and SHA-256 of that version of the report, which
was not kept apart from the version here, whose last section compares the two reviews. Its scripts and their
outputs are in the same folder; the numerical tests are supporting evidence only. Its headings number the paper's
lemmas one higher than the paper does: its Lemmas 3, 4 and 5 are the paper's Lemmas 2, 3 and 4. Neither reviewer
took part in writing the draft, and no human has reviewed the proof. The research run that wrote the draft also
had it checked by its own coordinator; that check is not kept here.

Both audits read the same revision, kept byte for byte in [revisions/](revisions/) with its PDF and the question.
Links in the audits and their folders to `MI-02.tex`, `question.txt`, `MI-02.pdf` or other files name the folders
they were written in: the mathematics check's `nla-blind-20261214-0656/MI-02/` is the referee audit and its folder
here, and the catalog snapshot they mention is the catalog's MI-02 page, listed below.

## What changed since the last audit

The paper is the reviewed draft in the template's frame, and its mathematics is unchanged. A line diff of the paper's
body against the reviewed source finds only these changes:

- New front matter in place of the draft's header line: the title, abstract, the question, its context with
  references, an example and what Lean checks. The example's identity for t = 1/2 is new; it is the route the Lean
  takes, and Lean checks it.
- The notation, Theorem 1 and the paragraph after it now stand under the heading "The result".
- A Lean line in Theorem 1 and under each of Lemmas 2, 3 and 4.
- Labels on the headings of Sections 2 and 5, so that the front matter can refer to them.
- The template's document class and style; the theorem and equation numbers are kept.
- A new closing section: AI disclosure and references.

On 20 December 2026 the files `paper/paper.tex` and `paper/paper.pdf` became `paper/preprint.tex` and
`paper/preprint.pdf`, and page one's foot gained one line: "Preprint, 20 December 2026. Not peer reviewed." Audits
name the paper by its old file name.

On 24 December 2026 the abstract and the context gained one clause and one sentence citing Tian and Xu's separate
proof (arXiv:2611.35532), and page one's date became 24 December 2026.

## Cited files kept elsewhere

| SHA-256 | File | Where |
|---|---|---|
| `5769cf6d…` | the catalog's MI-02 page ([mathematics check](2026-12-15-ai-mathematics-check.md)) | [catalog at `a80a92e`](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/matrix-inequalities-and-norms/MI-02/README.md) |
