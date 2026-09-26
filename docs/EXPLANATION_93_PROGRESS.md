# Explanation batch 93: no affected segment on an isolated whole cut

An empty whole-state boundary forces every original segment meeting the
removed subset to stay entirely inside it. Hence no maximal original class
is affected by the complementary selection. The actual whole-cut edge naming
therefore gives an equivalence from literal original edges, preserving each
port's original edge and every edge form, including inherited ends.

The existing physical general-cut phase reader consequently preserves every
literal original edge and port phase unconditionally in this isolated case. Its usual
original affected-bond diagonal condition is vacuous because the affected
class carrier is empty. No replacement phase assignment is invented.

The new module passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. Its six public declarations passed a targeted trust-zero
axioms audit using only `propext`, `Classical.choice`, and `Quot.sound`.

This establishes the whole-cut incidence and phase bridge. Transport to the
actual standalone outputs, their weak-degeneracy conditions and the combined
Stage 4 iteration remain separate obligations.
