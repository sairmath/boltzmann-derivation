# Chapter 7: complete original internal layer multigraph decoding

Source: Proposition 7.2, proof part 2, printed page 63. This batch extends
the actual decorated-forest decoder to every original internal layer bond.
Equality of the complete actual code supplies the equivalences and their
incidence laws; no graph isomorphism or desired reconstruction law is an
input hypothesis.

[DecoratedExtraBondCodeTransport](../Boltzmann/Combinatorics/DecoratedExtraBondCodeTransport.lean)
bundles the original atom count and extra-edge count with the already
counted decorated shape and endpoint word. Literal code equality transports
the whole extra-edge index carrier and both genuine-node/local-slot
endpoints, including zero counts.
[Proposition72ExtraCodePortTransport](../Boltzmann/HardSphere/Proposition72ExtraCodePortTransport.lean)
proves that this equality transport agrees with the actual original port
decoder. Both original side ports of every indexed extra edge therefore
map to the same indexed original target edge.

[Proposition72ExtraBondPortIncidence](../Boltzmann/HardSphere/Proposition72ExtraBondPortIncidence.lean)
constructs an equivalence of the complete original extra-edge complements.
Original side-port uniqueness proves preservation and reflection of exact
edge incidence for every original layer port. Distinct edges with identical
endpoint pairs remain distinct throughout.

[Proposition72FullLayerBondTransport](../Boltzmann/HardSphere/Proposition72FullLayerBondTransport.lean)
combines this equivalence with the already proved selected-forest decoder
using the literal forest/complement partition. The resulting complete
internal bond equivalence has exact port incidence in both directions and
preserves both original physical side ports.
[Proposition72FullLayerGraphDecoding](../Boltzmann/HardSphere/Proposition72FullLayerGraphDecoding.lean)
derives the full endpoint law from those two ports and constructs the
complete original induced-layer multigraph isomorphism.

This is a complete internal-layer graph decoder, not yet a whole molecule
decoder or Proposition 7.2. Cross-layer connections, complete particle lines
including empty lines, lifespans, initial links, root labels and the final
four-family real-scale estimate remain to be assembled. Proposition 7.5's
actual geometric event and physical associated integral equality remain
separate.

All five modules and the 27 new public declarations passed strict
trust-zero, warnings-as-errors and no-autoImplicit author checks at default
resources. The public declarations use only the standard three axioms.
Frozen successful receipts, exact source hashes and scoped registration
and documentation checks are in the local
`tmp/CHAPTER7_FULL_LAYER_DECODING_BATCH/review_manifest.json`.
Independent integration review remains separate from these author checks.
