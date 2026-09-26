# Explanation batch 108: complete actual detached cleanup invariants

Generalize local free-partition degree/direction/fixed-end invariants to any
selection, and isolated structural preservation to either layer. The original
upper-only public theorems retain their signatures. Exact induced lower
connectivity holds on retained endpoints even when entire lower components
are removed. Original UD endpoints and their connected degree-three witnesses
are retained under isolated removal in either one layer, so all original
Good connections survive in the same native output.

The source-selected detached lower cleanup now produces a native tally even
when its carrier is empty. That same free output and prescribed physical
SplittingData preserve regularity, no-repeat, UD, upper no-top, lower properness,
absence of original upper two-connections and zero lower weak count. It has
at least the initial Good count, at most the initial full upper count, and
every full lower component has a bond to the upper layer. Its tally's Four
cost is bounded by the original full lower-component count.

All five edited/new modules passed strict pinned Lean 4.32.1 compilation
with default budgets and linters. The five new public declarations and the
three retained public interfaces passed targeted trust-zero axiom checks
using only `propext`, `Classical.choice`, and `Quot.sound`.

The next consumer combines the one mixed execution with this one cleanup,
including its initial lower-component budget. Original Proposition 12.18
and Chapter 12–13 closure remain open.
