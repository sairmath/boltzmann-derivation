# Chapter 7: the counted actual forest shape reconstructs its original graph

Source: Proposition 7.2, proof part 2, printed page 63. The preceding
[shape batch](CHAPTER7_ACTUAL_FOREST_SHAPE_PROGRESS.md) constructed the
actual layer forest's finite shape in a carrier of size at most `3125^m`.
This batch proves that equal shapes reconstruct carrier-exact isomorphic
original selected forests, rather than merely producing shape codes.

[RankedForestAddressIncidence](../Boltzmann/Combinatorics/RankedForestAddressIncidence.lean)
proves that a parent and child form an actual edge exactly when their
addresses have the same root and differ by one child slot. An equivalence
of actual parent relations therefore recovers an equivalence on literal
edge identities and preserves the original unordered endpoints.

[RankedForestShapeVertices](../Boltzmann/Combinatorics/RankedForestShapeVertices.lean)
uses the complete constructed root slot trees to recover every original
vertex from its finite path. It proves both directions of the vertex
bijection, its exact address readback and the resulting forest isomorphism.
Empty carriers and isolated roots are included.

[RankedForestPlaneDecoding](../Boltzmann/Combinatorics/RankedForestPlaneDecoding.lean)
parses equal plane shapes into their ordered slot trees and recovers the
root-index equivalence, even for different original vertex and edge types.
It supplies the slot-tree correspondence required by the vertex decoder.
Its final forest isomorphism requires only equality of the constructed
plane shapes and a positive slot count.

[Proposition72ActualForestShapeDecoding](../Boltzmann/HardSphere/Proposition72ActualForestShapeDecoding.lean)
applies this decoder to the original molecule's selected layer forests.
Equality of the actual shapes, or equality of their numerical codes at
the same original atom count, constructs the original atom and selected
bond equivalences with their exact endpoint law. No vertex correspondence,
edge correspondence, graph-code injectivity or reconstruction oracle is
an additional assumption in either actual application.

This is a decoder for the selected forest. Full atom/port/end decorations,
extra bonds, particle lines, layers, initial links and root labels still
need to be assembled before counting complete molecule classes. The full
four-family Proposition 7.2 and the Proposition 7.5 physical event equality
remain open.

The four modules and ten public declarations passed strict trust-zero,
warnings-as-errors and no-autoImplicit checks at default resources. Public
axioms are limited to the standard three. Exact source receipts, public
axiom output and scoped documentation/registration checks are frozen in
the local `tmp/CHAPTER7_FOREST_DECODING_BATCH/review_manifest.json`.
Independent integration review remains separate from author checks.
