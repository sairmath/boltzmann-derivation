# Explanation batch 95: isolated physical weak-degeneracy bound

Construct actual native SplittingData using the existing physical output
phase reader for positions and velocities, literal original atom clocks,
and restrictions of the original edge, port and atom history. No output
phase or weak-degeneracy certificate is supplied as a premise.

Every weakly degenerate native atom on either isolated output reflects to
the same original atom with two distinct original incident edges and the
same velocities. On the actual free remainder, each weakly degenerate pair
reflects to the same distinct original ov-adjacent pair with unchanged clocks.
The native count in any retained original subset is therefore at most the
source count, by injections on atoms and two-element subsets. This applies
directly to the retained lower layer and its weak-degeneracy budget.

The module passed strict pinned Lean 4.32.1 compilation with default budgets
and linters. Its four public declarations passed a targeted trust-zero audit
using only `propext`, `Classical.choice`, and `Quot.sound`.

This closes isolated-rule weak-degeneracy transport for this same physical
reader. The combined Stage 4 execution still requires isolated remainder
structural and GoodUD/full-component preservation, and phase transport for
the unique-boundary rule remains separate.
