# Explanation batch 103: physical data on the same actual execution

The existing mixed Stage 4 producer is consumed once. Every recorded free
output carries the common actual physical SplittingData constructor from
its own preceding source; fixed-output tallies, terminal carrier, partition,
and UD-boundary counter remain the same generated witnesses.

Induction on that execution derives terminal lower weak-degeneracy count
at most the initial lower count. Neither the physical trace nor the producer
requires terminal physical or numerical certificates. Existing terminal
subset exclusions, structural invariants, full-component Four budget, and
Good-connection bounds are retained.

The module passed strict pinned Lean 4.32.1 compilation with default budgets
and linters. The three public declarations passed targeted trust-zero axiom
checks, using only `propext`, `Classical.choice`, and `Quot.sound`.

The next step sharpens the UD-boundary counter to the original full-upper
component budget. Original Stage 4 cleanup and later Chapter 12–13 consumers
remain open; this execution result is not a chapter closure.
