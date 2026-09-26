# Explanation batch 118: the first actual Stage 5 two-mark region

The original source cleanup and carrier producer now supplies a connected
region with exactly two degree-three atoms in each selected component.
The region is contained in the selected union H and is closed under all
surviving children in R.remaining. Degrees, bonds and every intermediate
path vertex are measured in that same whole remaining state. No unrelated
component is discarded before this selection.

The general C/O live-child branching bound is proved from literal bottom
ports. Distinct children require distinct ports of their original bonds.
At a degree-three atom, the existing live-port uniqueness theorem permits
at most one on the bottom side under the no-C-top-fixed-end condition;
regular serial O geometry is already part of that theorem. Other atoms
have at most two. The existing finite marked DAG selection then produces
the two-mark, child-closed region; its graph argument and numerical
selection bound are reused, not assumed or reproved. The source consumer
calls batch 117 once and retains its same Run and all prior conclusions.

Both new modules and all three public declarations pass pinned Lean 4.32.1
trust-zero compilation with warnings as errors, no auto-implicit parameters,
default budgets and linters. The axiom audit uses only propext,
Classical.choice and Quot.sound.

This implements the first region selection for the necessary general C/O
3COMPUP dependency of Proposition 12.18. It does not replace a legal
cutting trace by H's mathematical containment, nor assert a complete
3COMPUP run or gain. The live focus, actual cutting phases, cleanup and
gain connection remain to be constructed, alongside the lower step-(8)
producer, MAINUD, Stage 3 native bridge and original tally assembly.
