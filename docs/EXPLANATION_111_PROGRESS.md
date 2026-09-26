# Explanation batch 111: Stage 4 stopping conditions on the final output

The exact isolated native bond injection identifies each native subset's
boundary with the boundary of its literal original atom image. Every original
bond incident to a retained atom is retained because the removed set has empty
boundary. This proves equality of boundary cardinalities without a fresh-edge
or terminal-boundary premise.

Both original upper stopping conditions therefore survive isolated removal:
there is no nonempty isolated upper subset and no full upper subset with a
singleton boundary. The existing complete source theorem is strengthened by
appending these two conditions on its final post-cleanup actual molecule.
Its same execution, cleanup, physical data, counts, and previous conclusions
are retained. This strengthens that public result; it does not add another
producer. The isolated bond-range helper proof is merely exposed for reuse.

The three edited/new modules passed strict pinned Lean 4.32.1 compilation
with default budgets and linters. The three new public declarations and the
strengthened complete source theorem passed targeted trust-zero axiom checks
using only `propext`, `Classical.choice`, and `Quot.sound`.

The resulting source-generated Stage 4 output supplies the structural and
physical starting conditions for Stages 5 and 6. The Stage 3 native bridge,
Stage 5/6 production and original Proposition 12.18 tally are still required;
Chapter 12–13 closure is not claimed.
