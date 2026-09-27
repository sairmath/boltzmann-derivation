# Chapter 7: bounded actual forest children and injective addresses

Source: Proposition 7.2, proof part 2, printed page 63. This batch connects
the actual spanning forest to bounded local slots and constructs an
injective address for every original vertex. It does not assume an
injective graph code or a graph enumeration theorem.

[Proposition72ActualForestChildren](../Boltzmann/HardSphere/Proposition72ActualForestChildren.lean)
constructs the ranked orientation of the proved actual layer forest.
Every literal child edge maps to its parent's original incident port.
Applying the raw port-to-edge function recovers the same original edge,
so this map is injective and the complete child fiber has size at most
four. Original C and O atoms, edge identities and isolated vertices remain.

[RankedForestAddresses](../Boltzmann/Combinatorics/RankedForestAddresses.lean)
recurses down the strict actual rank to construct a root and a reverse
path of child slots. It proves the root/child readbacks and address
injectivity. The proof uses only the ranked orientation and the injective
local child slots; the actual application supplies both constructions.

[Proposition72ActualForestAddresses](../Boltzmann/HardSphere/Proposition72ActualForestAddresses.lean)
names each exact four-port fiber by `Fin 4` after the actual edge-to-port
embedding. It then instantiates the rank recursion on every original layer
atom. The address image has exactly the original layer atom count, also
for empty layers and isolated atoms.

These addresses still carry original root names and unbounded finite path
lengths. The exponential-size forest code, removal of those names,
complete original molecule reconstruction modulo isomorphism, root-label
bookkeeping and the four-family Proposition 7.2 assembly remain to be
proved. No full root-fiber cardinal bound is inferred just from this
injective address map. The Proposition 7.5 physical event equality remains
separate.

All three modules and twelve public declarations passed strict trust-zero,
warnings-as-errors and no-autoImplicit checks at default resources; public
axioms are limited to the standard three. Exact source hashes, successful
logs and scoped documentation/registration checks are in the local
`tmp/CHAPTER7_FOREST_ADDRESS_BATCH/review_manifest.json`. Independent
integration review is separate from the author checks.
