# Explanation batch 119: live focus and the first actual Stage 5 cut

The same source cleanup now supplies a lowest marked region anchor, its
live descendant focus, and the first actual cutting step. All of these
are evaluated in R.remaining, before any unrelated component is removed.
Every focus atom other than the anchor has degree four, proved from the
actual live path, region closure, lowest-mark choice and terminal degrees.
This supplies the initial local no-C-bottom/no-C-top conditions. The proof
uses only live-path inclusion into ambient order, never an identity with
the old ambient descendant set.

The first-cut rule pairs the anchor with a current degree-three
ov-neighbour whenever one exists, and cuts it alone otherwise. The general
C/O no-C-top pair has the original 33A shape: erasing its child in the
defining shape test leaves degree two at the parent, with its C-fixed ends
on the bottom side. The singleton has shape Three. Its one-step original
Run has zero Four count and 33A count exactly equal to the neighbour-test
indicator. The pair partner may lie outside the two-mark region but is
proved to remain in the selected union of whole current components.

The source theorem calls batch 118 once, retaining every prior witness
and conclusion. It appends this very first-cut Run to that same cleanup
Run. The concatenated literal step list, exact remaining complement, zero
Four count and additive 33A indicator are all proved on that same extended
Run. No detached-state containment substitutes for an actual cutting step.

All three new modules and nine public declarations pass pinned Lean 4.32.1
trust-zero compilation with warnings as errors, no auto-implicit parameters,
default budgets and linters. Axiom audits use only propext,
Classical.choice and Quot.sound.

This is the first actual cut of the general C/O 3COMPUP dependency for
Proposition 12.18. The post-cut local invariant, full fixed-focus sweep,
cleanup and gain still need construction. Lower step (8), MAINUD, Stage 3's
native bridge and the original full tally assembly also remain open.
