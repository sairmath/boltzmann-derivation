# Explanation batch 82: actual Stage 4 good-connection loss

The actual free output now satisfies the one-step Stage 4 GoodUD bound:
the original good count is at most the native good count plus two when
the unique boundary is a UD connection, and at most the native good count
when it is not a UD connection.

Every original UD bond other than the boundary has both endpoints outside
the removed upper subset, so the exact bond-image theorem lifts it to the
actual free output. Define saved bonds as the image of the native good
bonds under that same literal injection, and lost bonds as the original
good bonds outside this actual image.

A lost bond distinct from the boundary cannot have a degree-three
component witness: that witness transports to the actual output. Any
original companion other than the boundary also lifts and would keep the
bond good. Thus every such lost bond is connected via lower to the
boundary. If two distinct ones existed, uniqueness of the boundary's
lower endpoint and transitivity of exact lower connectivity would make
them companions of each other in the actual output. Therefore at most
one retained bond loses goodness, in addition to the boundary itself.

Counting first uses actual BondEdge identities, preserving parallel bonds.
A proved bijection then identifies these counts with the existing raw-edge
`proposition1218GoodUDConnections` finsets. No loss, goodness or native
connectivity certificate is assumed.

The new module passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. Its public theorem passed the targeted trust-zero
axioms audit using only `propext`, `Classical.choice`, and `Quot.sound`.

This is a single actual changing-carrier cut. Cumulative Four charging,
the bound on the number of lower-boundary cuts, phase-dependent weak
degeneracy and the terminal actual iteration are still outstanding.
