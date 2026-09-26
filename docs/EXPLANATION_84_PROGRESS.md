# Explanation batch 84: one-step full-component potential

Every full component of the actual free remainder maps to a full original
component that is not wholly removed. For a retained original atom in
that component, injectivity of the literal component map puts its native
lift in the same native full component, and exact degrees give degree four.
For a removed atom, degree four is precisely the original fullness
hypothesis on the removed set. A native representative shows that the
original component cannot be wholly contained in the removed set.

The resulting count is bounded by the original full components not
wholly removed. These are disjoint from the original full components
wholly removed, which are exactly the budget used by the already produced
actual fixed-output UP/DOWN Four tallies. Partitioning the original full
component finset proves the one-step potential inequality: removed full
component budget plus actual remainder full count is at most the original
full count.

This bound retains original component identities through the injection;
it does not charge each future step to the full initial count afresh.
The next consumer retains the same native run and tally while attaching
this potential inequality.

The new module passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. All three public declarations passed targeted
trust-zero axioms checks using only `propext`, `Classical.choice`, and
`Quot.sound`.

The changing-carrier iteration, total number of lower-boundary operations,
phase-dependent weak degeneracy and remaining Stage 4 cases are open.
