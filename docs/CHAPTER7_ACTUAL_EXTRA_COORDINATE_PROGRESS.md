# Chapter 7: original extra bonds in genuine shape-port coordinates

Source: Proposition 7.2, proof part 2, printed page 63. This batch replaces
raw port names in the extra-bond word by the counted forest's genuine-node
and local-slot coordinates. Both endpoints recover exactly the original
bond identity, and different original extra bonds have different records.

[Proposition72ActualShapePortCoordinates](../Boltzmann/HardSphere/Proposition72ActualShapePortCoordinates.lean)
constructs an equivalence between all original atom-owned layer ports and
the shape's genuine nodes paired with four local slots. It proves exact
original-port readback and membership of both side ports of every original
layer bond. The coordinate carrier has exactly four ports per original
layer atom, including empty layers.

[Proposition72ActualExtraBondCoordinates](../Boltzmann/HardSphere/Proposition72ActualExtraBondCoordinates.lean)
uses the existing equivalence enumerating the complete actual forest
complement, whose size is the original layer recollision count `R`. Each
entry records both original side ports in shape coordinates. Inverting
either coordinate gives the same original raw edge, which also proves
injectivity of the indexed word. Repeated endpoint-atom pairs are not
collapsed. The complete word carrier has size `(4*m)^(2*R)`.

[DecoratedForestExtraBondCounting](../Boltzmann/Combinatorics/DecoratedForestExtraBondCounting.lean)
combines the already counted decorated shape with the dependent word
carrier of its own shape coordinates. It proves the exact product
cardinality and the exponential-times-two-endpoint upper bound.
[Proposition72ActualDecoratedExtraBondCode](../Boltzmann/HardSphere/Proposition72ActualDecoratedExtraBondCode.lean)
constructs this joint code from the original layer and proves the full
ambient bound `(3125 * 2^33)^m * (4*m)^(2*R)`.

[RankedForestColoredIncidenceReadback](../Boltzmann/Combinatorics/RankedForestColoredIncidenceReadback.lean)
proves additional exact readbacks of the already constructed decorated
forest decoder: genuine-node coordinates, numeric addresses, directed
parents and children, and the precise local child slot of every original
selected edge. These facts are proved properties of that decoder, not
extra reconstruction premises supplied by a caller.

The complete original port-to-edge kernel, particle-line reconstruction
including empty lines, cross-layer connections, lifespans, initial links
and root labels still need to be assembled. The joint ambient code count
alone is not asserted to count full molecule classes. The four-family
Proposition 7.2 and Proposition 7.5 physical event equality remain open.

All five modules and 26 public declarations passed strict trust-zero,
warnings-as-errors and no-autoImplicit checks at default resources, with
only the standard three public axioms. Exact successful receipts and
scoped documentation/registration checks are in the local
`tmp/CHAPTER7_EXTRA_COORDINATE_BATCH/review_manifest.json`. Independent
integration review is separate from the author checks.
