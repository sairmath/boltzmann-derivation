# Locked paper version

## Supplied Alexander and BFK proof texts (2026-09-14)

The verbatim files `latex/Alexander.tex` and `latex/BFK.tex` are additional
proof texts for the inputs cited as [1] and [15], not a replacement paper
version. Their hashes, source locations, statement corrections, and precise
formalization scope are recorded in
[the Alexander/BFK source and handoff record](ALEXANDER_BFK_FORMALIZATION.md).
The arXiv v3 PDF hash below was rechecked for this work.

The 2026-09-15 continuation rechecked the same three source hashes and
reread the original/extended-flow conventions and Appendix A. Page 35 was
also rendered for visual verification of Remark 4.2 and Proposition 4.5.
No source text or paper version was changed.

The first-band history audit after `f0ab76f` again checked the PDF and both
TeX hashes, reread printed pages 27-30 and 35, and visually inspected
rendered pages 30 and 35. Its counterexample concerns the existing prefix
oracle's zero-layer extrapolation, not a changed paper version or a claim
that physical truncated dynamics do not exist.

The 2026-09-16 history translation reread both supplied TeX texts and the
complete locked definitions on printed pages 27-30 and 35, with page 35
visually inspected again. All three locked source hashes are unchanged.
The particle-count convention in the concrete gate is explicitly the
carrier in Proposition 4.5(5); equivalence to the separate printed
atom-count reading is not asserted. Existing time-layer definitions are
preserved rather than silently rewritten.

| Field | Value |
|---|---|
| Title | Long time derivation of the Boltzmann equation from hard sphere dynamics |
| Authors | Yu Deng, Zaher Hani, Xiao Ma |
| arXiv identifier | 2408.07818 |
| Locked version | v3 |
| Pages | 192 |
| SHA-256 | `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed` |
| Canonical URL | https://arxiv.org/abs/2408.07818v3 |
| Local immutable source | `../paper/2408.07818v3.pdf` relative to the parent `Boltzmann` directory |
| Metadata verified | 2026-08-06 |

The independent Git repository does not duplicate the PDF. A fresh checkout
must retrieve exactly v3 and verify the hash before using it as a source.
