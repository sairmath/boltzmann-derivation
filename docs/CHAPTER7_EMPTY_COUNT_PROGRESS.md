# Chapter 7: actual empty-edge counts fit the original rho budget

Source: Proposition 7.2, proof parts 2 and 3, printed page 63, with the
existing Definition 3.20(1b) induced-empty root theorem. The previous batch
added an empty-edge count to the actual cut incidence code so that every
empty edge and particle line could be recovered. This batch proves the
quantitative cost of all choices of those counts.

[Proposition72ActualCutEmptyCount](../Boltzmann/HardSphere/Proposition72ActualCutEmptyCount.lean)
constructs the exact equivalence between the original induced-empty-line
slots and all empty edges of the actual cut. Surjectivity uses the proved
two-branch cut-edge carrier and its exact edge-form readback. The existing
`inducedEmptyLineEmbeddingCrossing` then bounds this count by the original
Definition 7.1 crossing number. No atom-free line is discarded and no new
root property is assumed. The resulting bounded coordinate reads the SAME
count stored in the actual cut incidence code.

[Proposition72RealScaleEmptyCounts](../Boltzmann/Estimates/Proposition72RealScaleEmptyCounts.lean)
reads all these coordinates from the original real-scale source clauses.
The complete carrier of alternative counts has cardinality at most
`product_layer (s_layer + 1) <= 2^(sum_layer s_layer) <= 2^rho`.
For `|log epsilon| >= 2` this is at most `|log epsilon|^rho`. The bound uses
the original rho and is independent of the number of layers. A zero-root
layer contributes exactly one possible count.

This closes the new empty-count factor only. Complete matching/merging,
lifespans, initial links and root labels must still be combined with the
actual cut decoder and existing source reconstruction. The full fixed-root
quotient injection, four-family Proposition 7.2 and Proposition 7.5 remain
separate. Existing occurrence-quotient and source-cut reassembly results are
to be reused rather than reimplemented.

Both modules and nine public declarations passed strict trust-zero,
warnings-as-errors and no-autoImplicit checks at default resources. The
public axioms are standard only. Frozen receipts, source hashes and scoped
documentation/registration checks are in the local
`tmp/CHAPTER7_EMPTY_COUNT_BATCH/review_manifest.json`.
Independent integration review remains separate from these author checks.
