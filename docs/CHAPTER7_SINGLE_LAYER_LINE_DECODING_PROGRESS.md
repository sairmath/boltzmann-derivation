# Chapter 7: complete actual cut edge and particle-line decoding

Source: Proposition 7.2, proof parts 2 and 3, printed page 63. This batch
constructs complete atom, port, edge and particle-line equivalences from
actual single-layer code equality. It applies them to the existing actual
temporal cuts, including all induced empty lines. It supplies neither a
whole-molecule isomorphism nor the final quotient counting injection.

[OriginalLineSerialComponents](../Boltzmann/Molecule/OriginalLineSerialComponents.lean)
proves that the original line-path certificate identifies the generated
local serial-component quotient with the complete original line carrier.
The empty-line case uses its actual singleton edge fiber. This proves
injectivity of the existing old-line projection only for original certified
paths, without asserting it for arbitrary raw cuts.
[LocalPortIncidenceEquiv](../Boltzmann/Molecule/LocalPortIncidenceEquiv.lean)
records complete atom, edge and port maps and local incidence/pairing laws;
it contains no line map or global line kernel.
[LineEquivOfLocalPortIncidence](../Boltzmann/Molecule/LineEquivOfLocalPortIncidence.lean)
derives the line equivalence and exact owner readback from those local laws
and the actual line-path certificates.

The remaining modules construct those inputs from the actual code.
[Proposition72SingleLayerPortTransport](../Boltzmann/HardSphere/Proposition72SingleLayerPortTransport.lean)
extends the complete layer decoder to all original atoms, ports and bonds
when the selected layer contains every atom. It proves atom incidence,
physical side, original edge form and local same-line pairing readback.
[Proposition72SingleLayerPortKernel](../Boltzmann/HardSphere/Proposition72SingleLayerPortKernel.lean)
proves both directions of the full port-edge kernel. Bonds use the actual
decoded bond incidence; non-bonds use the proved original end arities.
The kernel is a theorem, not an additional reconstruction hypothesis.

[Proposition72SingleLayerEdgeDecoding](../Boltzmann/HardSphere/Proposition72SingleLayerEdgeDecoding.lean)
adds the number of original empty edges to the actual code. Equality of
that count transports the complete finite enumeration of empty identities.
The existing edge reconstruction then combines this with the proved actual
port kernel. Every edge is recovered, and its bond/free/fixed/empty form is
proved invariant. Empty identities are not generated from fictitious ports.
[Proposition72SingleLayerLineDecoding](../Boltzmann/HardSphere/Proposition72SingleLayerLineDecoding.lean)
constructs the local incidence datum from these actual maps and laws, then
recovers every original particle line and its exact edge and port owners.

[Proposition72ActualCutLineDecoding](../Boltzmann/HardSphere/Proposition72ActualCutLineDecoding.lean)
applies this construction to the already existing temporal cut. Its
all-atom premise is the existing sole-layer theorem. Decorations are read
from that actual cut, so original crossing bonds receive their true cut-end
forms. The decoder covers every original or induced empty line in the cut.

The new empty-edge count still needs its quantitative budget in the final
assembly. Cross-layer matching and merging, original lifespans, initial
links, root labels, the full fixed-root quotient injection and the real-scale
four-family bound remain to be assembled. The actual geometric-event and
physical-integral equality of Proposition 7.5 remains separate.

All eight modules and 44 public declarations passed strict trust-zero,
warnings-as-errors and no-autoImplicit author checks at default resources.
Public declarations use only the standard three axioms. Frozen successful
receipts, source hashes and scoped documentation/registration checks are in
the local `tmp/CHAPTER7_SINGLE_LAYER_LINE_DECODING_BATCH/review_manifest.json`.
Independent integration review remains separate from the author checks.
