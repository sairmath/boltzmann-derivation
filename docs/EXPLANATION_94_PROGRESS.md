# Explanation batch 94: actual isolated standalone edge and phase transport

Compose the actual standalone edge-subtype decoder with the isolated whole-cut
edge equivalence. The result embeds each of the two actual output edge carriers
into original edges, preserves the literal edge at every decoded native port,
and preserves every native edge form. Empty inherited edges are included.

The actual standalone phase reader is the restriction of the existing physical
general-cut reader to its exact allocated edge subtype. On an isolated cut,
every native edge therefore reads its literal original phase. This is an
unconditional equality on the actual outputs, not a separately chosen output
phase assignment or supplied native certificate.

The module passed strict pinned Lean 4.32.1 compilation with default budgets
and linters. All five public declarations passed a targeted trust-zero audit
using only `propext`, `Classical.choice`, and `Quot.sound`.

Weak-degeneracy transport is the immediate next consumer. The isolated actual
remainder's complete Stage 4 invariants and combined execution are not yet
claimed.
