# Chapter 7: actual decorated forest codes and their exact readback

Source: Proposition 7.2, proof part 2, printed page 63. This batch puts
the original local atom and port information on the counted forest shape.
Equal complete decorated codes construct an isomorphism of the original
selected forests preserving every stored local decoration. The complete
fixed-size decorated carrier has size at most `(3125 * 2^33)^m`.

[SlotForestShapeCounting](../Boltzmann/Combinatorics/SlotForestShapeCounting.lean)
uses the existing plane-forest code for ordered slot trees at all root
positions. The genuine-node carrier consists of exact root/path pairs
and has precisely `m` nodes. Giving each genuine node a value in a finite
carrier of size `D` multiplies the exponential base by `D`; no vertex-label
factorial is introduced.

[RankedForestShapeCoordinates](../Boltzmann/Combinatorics/RankedForestShapeCoordinates.lean)
constructs the actual original-vertex/genuine-node equivalence from the
already proved finite path domains. It stores arbitrary original vertex
decorations at those nodes and proves exact readback at every original
vertex. Empty carriers and isolated atoms are included.

[RankedForestColoredDecoding](../Boltzmann/Combinatorics/RankedForestColoredDecoding.lean)
bundles the original size with its decorated shape, allowing comparison
across different original carrier types. Equal codes transport genuine
nodes and their stored values. The constructed vertex map preserves
numeric root/path addresses, hence every actual parent relation and every
literal forest edge. The final result is a forest isomorphism together
with preservation of the entire original vertex decoration.

[Proposition72ActualAtomDecorations](../Boltzmann/HardSphere/Proposition72ActualAtomDecorations.lean)
names each original four-port fiber using exactly the enumeration that
supplies the existing child slots. The decoration records the C/O kind,
all four port sides, all four bond/end forms including fixed/free status,
the original selected incoming-edge markers, and all sixteen local
particle-line equality bits. These fields are read from actual incidence
data. The complete ambient local carrier has size `2^33`; no raw particle
labels are charged to this constant.

[Proposition72ActualDecoratedForest](../Boltzmann/HardSphere/Proposition72ActualDecoratedForest.lean)
applies both the producer and decoder to the actual selected layer forest.
It proves original-atom readback and constructs a decoration-preserving
original forest isomorphism from equality of actual decorated codes. It
also proves the full fixed-size ambient bound `(3125 * 2^33)^m`, whose
base is independent of the layer count, rho and particle labels.

This is the decorated selected-forest factor. The original extra-bond and
cross-layer connections, complete port-to-edge and particle-line
reconstruction, empty particle lines, lifespans, initial links and root
labels still need to be assembled into the complete molecule decoder and
the four-family Proposition 7.2 estimate. No full molecule-class injection
is inferred from the selected-forest decoder. Proposition 7.5's physical
event equality remains separate.

The five modules and 44 public declarations passed strict trust-zero,
warnings-as-errors and no-autoImplicit checks at default resources; public
axioms are limited to the standard three. Exact source receipts and scoped
documentation/registration checks are in the local
`tmp/CHAPTER7_DECORATED_FOREST_BATCH/review_manifest.json`. Independent
integration review is separate from author checks.
