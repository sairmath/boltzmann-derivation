# Actual body events at any one fixed external root set

The actual Definition-5.3 body event is now proved pointwise invariant under
the EXISTING single-layer rerooting. On one original physical-input conull
set, every positive layer and every specified external root subset has an
actual bounded full C-representative, unique up to an isomorphism preserving
ALL physical labels. The external root set may in particular be [s].

This does not introduce a new quotient or sum over root markings. It does
not assert that a fixed-input event is invariant under arbitrary nonroot
particle renaming, nor does it prove the later paper-class averaging.

## Exact proof and reuse

[Section5TopologicalRerooting](../Boltzmann/HardSphere/Section5TopologicalRerooting.lean)
uses the existing `definition57RerootMoleculeData` and its well-formedness
proof. Incidence, start layers, atom layers, initial links, physical names
and the actual selected subset trajectory remain literally unchanged.
The genuine body-reduction certificate transports both ways with the same
segment bijection, collision and overlap correspondences, event times,
layer windows and particle-line reader. This is pointwise even at inputs
outside the conull regular set. It neither uses nor proves the separate
stronger ungated Footnote-7 clause.

The original no-link and exact component-bound predicates are unchanged,
so rerooting stays in the existing bounded physical carrier. The already
proved canonical bounded body-reduction existence supplies the new
fixed-root existence theorem; there is no second construction of a
canonical dynamics or of its molecule.

[Section5TopologicalFixedRootUniqueness](../Boltzmann/HardSphere/Section5TopologicalFixedRootUniqueness.lean)
reroots two actual supported molecules to the complete physical root set
and consumes the EXISTING normalized C-reduction uniqueness theorem. Its
physical label law transports the prescribed common root marking back.
The existing single-layer recovery isomorphism then restores the exact
original molecule data, including finish layers. The result preserves all
physical names, which is precisely the relation needed at a fixed initial
configuration. No new incidence-path or collision-uniqueness proof is made.

## Scope still open

The existing all-root [N] indicator partition remains proved and unchanged.
This batch supplies genuine actual existence and physical uniqueness for
arbitrary fixed root sets, without replacing it with an unproved coarser
paper-quotient partition. Actual Penrose evaluation/dynamics factorization,
the later legitimate nonroot averaging, whole-operator (5.88), reverse
(5.94), full (5.92), and the relevant analytic domains remain separate.

The [original full-source multiplicity batch](CHAPTER5_ORIGINAL_FULL_SOURCE_MULTIPLICITY.md)
has already discharged the no-fixed-end source/target counting and the
complete nested-weight reindexing. Those proofs are directly reused.
Chapter 3 and Chapter 4 are closed; Chapters 6 and 7 remain deferred.

## Verification

Only these two new modules and their eight new public declarations are
checked: strict default trust/resource settings, warnings as errors and
the standard three-axiom allowlist. Existing imported modules and public
proofs are not recompiled or reaudited. The usual eight registries/status
files are updated and all four protected overview files remain unchanged.
Receipts and the fixed review manifest are in
`tmp/CHAPTER5_BODY_FIXED_ROOT_BATCH/`.
