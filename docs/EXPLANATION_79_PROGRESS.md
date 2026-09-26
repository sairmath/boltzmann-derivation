# Explanation batch 79: lift retained bonds into the actual free output

Opposite selected ports on the same original edge still share their raw
cut edge. The proof uses the existing original-adjacency and selected-port
fiber theorems: adjacent original indices leave no possible intermediate
selected index, including in an affected maximal segment.

An original bond with both endpoints selected therefore lifts to an actual
free-output bond. Both literal endpoint ports and both decoded atoms are
retained exactly. The actual port equivalence constructs its native ports;
their opposite sides and common edge force bond form by native arity.
This result applies to arbitrary selections without a convexity premise.

For the unique-boundary Stage 4 cut, combine this lift with the batch 77
literal bond embedding. The very same embedding now has image exactly the
original bonds whose two endpoints remain. This retains parallel-edge
identity and establishes both directions needed for induced connectivity.

The new module passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. Its three public declarations passed targeted
trust-zero axioms checks, using only `propext`, `Classical.choice`, and
`Quot.sound`. Three existing direct dependency modules missing local oleans
were compiled individually; no historical or package rebuild was run.

Exact lower components, good-connection loss, phase-dependent weak
degeneracy, cumulative Four charging and actual iteration remain open.
