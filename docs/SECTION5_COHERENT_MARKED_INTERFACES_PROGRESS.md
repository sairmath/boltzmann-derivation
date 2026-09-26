# Marked naturality inputs from actual coherent interfaces

`Boltzmann/HardSphere/Section5CoherentMarkedInterfaces.lean` constructs the
existing `Definition514MarkedDataIso` for every piece of two coherently
isomorphic original pregluing sequences. It discharges the previous-label
marking law from their actual structure, rather than adding that law as a
new assumption.

For a later piece, the marking is exactly the range of the preceding
root-line interface. The original commuting square and its inverse
transport membership. For the first piece, the original pregluing field
identifies the marking with the initial-link support; the molecule-data
isomorphism preserves that support. Both arguments use the same piece map
already present in `CoherentIso`.

The result permits intermediate literal root sets to differ. It does not
assume physical-label preservation, equality of the whole root family, a
label kernel, a forward-image relation, or nonzero weights. Its consumer
interface is the existing marked integral naturality API with moving root
labels. Operator covariance, input-function compatibility through the
iteration, class multiplicities and the physical recurrence remain separate
proof obligations. This is not a chapter-closure claim.

Validation uses Lean 4.32.1 at trust level zero, warnings as errors, disabled
implicit variables and default resource budgets. Both public declarations
are included in the targeted axiom audit, permitting only `propext`,
`Classical.choice` and `Quot.sound`.
