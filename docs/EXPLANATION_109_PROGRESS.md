# Explanation batch 109: initial full lower budget for cleanup

The nonincreasing part of the actual fixed full-component injection needs
no assumption about which layer contains the removed set. Exchanging the
two layer labels in that counting argument gives the full lower-component
bound; it does not assert a reversed UD orientation. The isolated inequality
already has the same generality.

Induction on the same mixed actual trace shows that the full lower count
at the input of detached cleanup is at most the initial full lower count.
Thus the cleanup cost from batch108 is paid from the original molecule,
without introducing an independent terminal count hypothesis.

Both modules passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. All four public declarations passed targeted trust-zero
axiom checks using only `propext`, `Classical.choice`, and `Quot.sound`.

Next combine the existing single physical execution and single cleanup into
the source-generated Stage 4 output for the original Stage 5/6 consumers.
Original Proposition 12.18 and Chapter 12–13 closure remain open.
