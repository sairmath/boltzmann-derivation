# Chapter 7: actual finite paths and an exponential forest shape carrier

Source: Proposition 7.2, proof part 2, printed page 63. This batch constructs
the shape of the actual layer spanning forest in a carrier of size at most
`3125^m`, where `m` is the original layer atom count. The constant is independent
of the layer count. It reuses the existing plane-tree parser and counting
kernel and does not assume an injective molecule code.

[SlotTreePlaneEncoding](../Boltzmann/Combinatorics/SlotTreePlaneEncoding.lean)
represents every fixed child slot, including absent children. Expanding a
four-slot tree into a plane tree retains these positions and is injective.
[SlotTreeFinitePathDomain](../Boltzmann/Combinatorics/SlotTreeFinitePathDomain.lean)
constructs a slot tree from any finite prefix-closed path domain, recursing
on strictly decreasing cardinality. Its paths are exactly the original
domain and its genuine vertex count is exactly the domain cardinality.

[RankedForestPathDomain](../Boltzmann/Combinatorics/RankedForestPathDomain.lean)
proves that every suffix of an actual reverse address reaches an original
ancestor. Consequently each root's forward path domain is prefix closed;
this property is proved from the actual parent recursion. The constructed
root trees together contain each original vertex exactly once, including
isolated vertices.

[PlaneForestCounting](../Boltzmann/Combinatorics/PlaneForestCounting.lean)
extends the existing complete-tree parser to ordered forests. A bounded
forest with `n` plane nodes has an injective base-`k+1` code and its complete
ambient carrier has cardinality at most `(k+1)^n`.
[RankedForestPlaneEncoding](../Boltzmann/Combinatorics/RankedForestPlaneEncoding.lean)
enumerates the original vertex carrier once, keeping one root position per
vertex and every absent child position. Its plane shape has exactly
`(k+1)*m` nodes and at most `k` children per node.

[Proposition72ActualLayerForestShape](../Boltzmann/HardSphere/Proposition72ActualLayerForestShape.lean)
applies these constructions to the actual four-port layer forest. It
produces its numerical shape code and bounds the complete shape carrier
by `5^(5*m) = 3125^m`. Empty layers are included. The forest, orientation,
child slots, prefix closure, node count and degree bound are all supplied
by proved constructions on the original molecule.

This is the actual forest shape factor. The complete original molecule
decoder modulo isomorphism, atom/port/serial/end decorations, extra-bond
recombination, root-label bookkeeping and the four-family Proposition 7.2
assembly remain to be proved. In particular, a code for the shape alone
is not claimed to be injective on complete molecules. The Proposition 7.5
physical event equality remains separate.

All six modules passed strict trust-zero, warnings-as-errors and
no-autoImplicit checks at default resources. The batch's 43 public
declarations are listed in the local
`tmp/CHAPTER7_FOREST_SHAPE_BATCH/declarations.json`; the corresponding
public-axiom check and exact successful source receipts are recorded in
`tmp/CHAPTER7_FOREST_SHAPE_BATCH/review_manifest.json`. Independent
integration review is separate from these author checks.
