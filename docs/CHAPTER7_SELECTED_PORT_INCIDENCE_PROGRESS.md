# Chapter 7: exact original port incidence for the decoded selected forest

Source: Proposition 7.2, proof part 2, printed page 63. This batch proves
that the actual decorated-code decoder preserves and reflects selected
forest-edge incidence on the original port carriers. It constructs the
port equivalence and proves its required laws; none is supplied as an
extra reconstruction hypothesis.

[Proposition72DecoratedPortTransport](../Boltzmann/HardSphere/Proposition72DecoratedPortTransport.lean)
uses the already recovered atom equivalence and the original four-port
charts to construct the complete layer-port equivalence. Exact decoration
readback proves preservation of original atom kind, local side, bond/end
form including fixed/free status, and the local particle-line pairing
relation in both directions.

[PortAtAtomEdgeInjective](../Boltzmann/Molecule/PortAtAtomEdgeInjective.lean)
proves that an original edge has at most one port at an original atom.
Equal-side ports use the existing side-arity theorem; opposite-side ports
would create a forbidden parent loop. Original end edges use their proved
arities. This does not collapse distinct parallel edge identities.

[Proposition72ActualForestChildren](../Boltzmann/HardSphere/Proposition72ActualForestChildren.lean)
is extended only by a public wrapper for its already proved private
parent-port/edge readback. The existing construction and declarations are
unchanged; the proof is reused rather than duplicated.
[Proposition72ActualForestPorts](../Boltzmann/HardSphere/Proposition72ActualForestPorts.lean)
then produces every selected edge's original parent-slot port, reads its
original raw edge, proves that every port of that edge belongs to a ranked
endpoint and proves uniqueness at the ranked parent.

[Proposition72SelectedForestPortTransport](../Boltzmann/HardSphere/Proposition72SelectedForestPortTransport.lean)
maps the parent-slot port using the proved child-slot readback. At the
ranked child it uses the actual incoming marker and uniqueness of the
original incoming edge. These two cases prove forward incidence for every
original selected-edge port. The reverse direction uses the full port
equivalence and the original side-port arity, yielding an exact iff on
the original edge identity.

The analogous extra-edge incidence and the complete layer edge assembly
remain to be connected. Particle-line reconstruction including empty
lines, cross-layer connections, lifespans, initial links, root labels and
the four-family Proposition 7.2 estimate remain separate. Proposition 7.5's
physical event equality is not closed by these finite incidence results.

Four new modules and the one extended module passed strict trust-zero,
warnings-as-errors and no-autoImplicit checks at default resources. The
22 new public declarations have only the standard three axioms. Exact
successful receipts and scoped documentation/registration checks are in
the local `tmp/CHAPTER7_SELECTED_PORT_INCIDENCE_BATCH/review_manifest.json`.
Independent integration review is separate from the author checks.
