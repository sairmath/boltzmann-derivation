# Explanation batch 101: physical phase through the unique-boundary actual cut

Parent-convex original selections induce convex original atom indices on
every maximal segment. A selected top port at the anchor reads its original
preceding bond. Every other selected top port has selected predecessor exactly
one original index earlier; a larger gap contradicts convexity. Selected
bottom ports already read their own original bond labels.

The actual ordered cut incidence at every retained port therefore agrees
with the original bond-to-output phase label. Lifting through the literal
original-port bridge proves that the existing whole-cut physical reader
retains each selected port's original phase. Restricting that same reader
to the actual standalone free output gives the native port statement.
The unique-boundary source rule supplies convexity internally, with no
phase-diagonal or native output equality premise.

The module passed strict pinned Lean 4.32.1 compilation with default budgets
and linters. Its three public declarations passed a targeted trust-zero
audit using only `propext`, `Classical.choice`, and `Quot.sound`.

This supplies the physical phase bridge needed by the unique-boundary weak-
degeneracy argument. Propagation of that bound along the combined actual
execution and remaining original consumers are still to be connected.
