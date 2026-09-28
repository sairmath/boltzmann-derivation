# Finite canonical selection from the established actual dynamics

The finite-certificate existence input of the existing canonical selector is now discharged by the already proved Chapter-4 Alexander/BFK construction. This is a connection of existing results, not a second dynamics construction or an identification of distinct governing rules.

## Exact result and reuse

[AlexanderFiniteCanonicalSelection](../Boltzmann/HardSphere/AlexanderFiniteCanonicalSelection.lean) directly consumes the existing ordinary-volume almost-everywhere certificate with its global collision bound for an arbitrary fixed governing property. The same certificate therefore has finite collision times on every bounded horizon. That proved joint existence statement supplies the existing canonical finite selector. The selected certificate itself carries all-horizon finiteness, without a separate existence premise.

The selector retains its literal joint-failure exceptional set. A concrete finite certificate can thus prove its own initial point lies outside that set. No arbitrary point is inferred to belong to a merely almost-everywhere construction domain.

[Section15ConstructedPrescribedSelection](../Boltzmann/Molecule/Section15ConstructedPrescribedSelection.lean) applies this construction to the same computed prescribed-history governing rule used by the existing assembly theorem. For the original complete regular all-C state, original strict time domain and injective clocks, the selected certificate has exactly the inverse-clock assembled trajectory. Its associated topological reduction and every raw flow value follow from the existing pointwise selection and finite-history uniqueness results. The original normalized particles, layer width, atom clocks and state are preserved.

## Verification and remaining scope

Both new modules passed strict checks with trust zero, warnings as errors, no automatic implicit parameters and default resources. All four public declarations passed one audit using only the three standard Lean axioms. Exact source and audit receipts are in `tmp/CHAPTER7_CONSTRUCTED_FINITE_SELECTION_BATCH`.

Ten missing old compiled dependencies were reused from the coordinator's verified integration source `538100c0b8c688802c358bf9f1cda35d09ca8962`. All 322 transitive source files, the toolchain and the package manifest were checked before reuse. Only missing local objects were copied; their hashes were verified. No old source was rebuilt and no upstream object or trace was modified.

The governing rule is the existing computed history Boolean. Identification with the original Definition-3.17 oracle, the original physical indicator and its measurable flow, mixed all-O deletion transport, and the printed (7.8) input-sign comparison remain separate. This batch does not close Proposition 7.5 or Chapter 7. The already established ordinary-AE finite-existence theorem is no longer listed as a missing input.
