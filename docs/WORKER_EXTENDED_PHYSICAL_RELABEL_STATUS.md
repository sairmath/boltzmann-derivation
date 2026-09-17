# Physical particle relabel covariance of actual E dynamics

## Assignment and exact scope

Branch: `worker/extended-physical-relabel-covariance`.
Worktree: `boltzmann-worker-extended-separation`.
Requested verified base: `92a56a3215873bf434b3630916c9eaf89e0b5b5b` (C483).
The branch was created directly at that commit. This delivery does not
depend on the separate joint event-measurability branch.

The physical action is the existing
`Boltzmann.Statistical.relabelConfiguration sigma initial`, whose value
at label `i` is `initial (sigma i)`. Thus an OLD particle label `i` becomes
the NEW label `sigma.symm i`. The corresponding actual unordered collision
pair is mapped by `mapDistinctLabelPair sigma.symm`, without selecting
an orientation or replacing physical labels by molecular labels.

The results concern genuine E certificates, selected E-flow covariance
on one initial full-volume domain for all permutations and all times,
and raw original-fiber density transport covariance at each fixed time.
No dynamics definition, history-dependent T governing property, profile,
BFK module, or original E/O comparison is modified.

## Actual certificates and a common initial domain

`ExtendedPhysicalRelabelCertificate.lean` reuses the proved coordinate
conjugacy laws for actual admissible trajectories, precollisions, collisions,
and pointwise free flight. The constant-true E gate is compatible with
every physical permutation. Its constructed `physicalRelabel` certificate
has trajectory literally equal to the pointwise configuration relabeling
of the source trajectory. The unordered-pair collision equivalence
explicitly uses the inverse permutation. Time zero and the existing
one-sided derivative convention are retained by the same trajectory laws.

`ExtendedPhysicalRelabelDomain.lean` defines the exceptional set as the
union, over the finite type of permutations of `Fin N`, of the preimages
of the ORIGINAL Alexander exceptional set. Existing permutation measure
preservation proves every term null, hence proves this explicit enlarged
set null. It contains the original set and is invariant under all physical
relabelings. No claim is made that the original exceptional set itself
was invariant or that its entire original complement is preserved.

`ExtendedPhysicalRelabelFlow.lean` applies Alexander uniqueness at the
relabeled good initial state to the constructed certificate. Equality
holds as whole trajectories, before querying any time. Consequently one
initial full-volume set works for ALL finite physical permutations,
ALL times, and ALL separate raw fallback choices on the two sides.
This last statement only evaluates good initial states and their good
relabelings; it asserts nothing about arbitrary values on bad inputs.

## Original fibers and density transport

`ExtendedPhysicalRelabelMeasure.lean` proves that physical relabeling
preserves outer volume of arbitrary sets using the existing measurable
equivalence and inverse map. It also exposes the already proved actual
identity-fallback E forward-null-image theorem for an arbitrary particle
count `N`. The existing empty physical collision-word incidence has
line count definitionally `N`; dimension and diameter positivity come
from the unchanged context, so no new hypothesis is required.

The fiber argument compares the actual fixed-query map `F` with its
conjugate `R.symm o F o R`. Initial AE commutation alone is insufficient
to identify their raw fibers. Both maps' forward-null-image laws are
proved and supplied to the existing
`Boltzmann.Molecule.ae_rawFiber_equiv_of_nullImages` theorem from
`ExtendedAESelectionIndependence.lean`. The images of the actual
disagreement set under BOTH maps are discarded. Outside those output
null sets, that theorem identifies every original input in both fibers.
Composing with the exact relabeling equivalence gives a raw-fiber
correspondence whose forward point is `R initial` and inverse point is
`R.symm initial`.

The resulting density identity has the convention
`P_query f (R output) = P_query (f o R) output`, where `P_query` is the
literal sum of the original density over the FULL raw preimage subtype
of the existing selected E map. The output exceptional set may depend
on the fixed query; it is not promoted to one output set before all
times. The same output AE set works for all finite physical permutations
and all real densities. Literal sum equalities do not by themselves
assert convergence of arbitrary real-density series.

The same exact fiber equivalence separately proves equivalence of actual
summability. If the original real density is AE invariant under all
physical permutations, the forward E image of its density-disagreement
set is also null. Removing that image controls EVERY initial point in
the output fiber and proves that its raw E transport remains AE symmetric.
The symmetry result does not silently replace densities inside a fiber
using only initial-side AE equality. Existing absolute-summability and
integrability results remain available when the density is integrable;
no integrability is needed for the stated literal-series identities.

## Remaining assumptions and source map

The dynamical results take the existing
`Proposition45AlexanderAERegularityInput reading context`. They add no
measurable trajectory-selection assumption, measurable word-selection
assumption, relabel-covariance premise, supplemental contact regularity,
or conclusion-shaped transport premise. The E proofs use its E
certificates, E uniqueness, and the finite-history consequences used
by the existing forward-null-image theorem. No T covariance is assumed.

The existing context retains `d >= 2`, positive diameter, positive `tau`,
and its `SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle`
field. This delivery neither implements that pre-existing T interface
nor assumes its semantic certification. Its existence as part of the
original input type is not a new theorem proved here. The physical
results impose no additional lower bound on the particle count.

The transport statement uses the existing SPECIFIC identity fallback,
whose forward-null-image law is proved. Arbitrary bad-state fallback
maps are not claimed to preserve null images or have covariant raw
fiber sums. Their harmlessness for flow covariance on the common GOOD
initial domain is a separate statement.

Locked source: arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Definition 3.7 (printed p. 27) supplies admissibility and collisions;
Definition 3.15 and equation (3.4) (pp. 29-30) supply the modified
certificate and original-fiber sum; Definition 4.1 (p. 35) supplies
the constant-true E gate. Proposition 4.5(1) and its complete Appendix A
proof (pp. 35 and 186-188) supply the explicit Alexander input boundary.
Physical relabel covariance is derived from these definitions and
existing results; it is not presented as a separate numbered assertion
quoted verbatim from the paper.

## Public declarations and verification

All 33 new public declarations are registered exactly once in
`scripts/AxiomAudit.lean` and `blueprint/lean_decls`. The six new modules
have the following inventory.

In `Boltzmann.HardSphere`, the certificate module exports:

- `physicalRelabelTrajectory`
- `physicalRelabelTrajectory_apply`
- `trajectoryConjugate_physicalRelabel`
- `precollisionalAt_physicalRelabel_iff`
- `collisionAtPair_physicalRelabel_iff`
- `collisionAt_physicalRelabel_iff`
- `particlePairPrecollisionalAt_physicalRelabel_iff`
- `particlePairCollisionAt_physicalRelabel_iff`
- `AdmissibleTrajectory.physicalRelabel`
- `modifiedFreeFlightAt_physicalRelabel_iff`
- `ExtendedDynamicsCertificate.physicalRelabel`
- `ExtendedDynamicsCertificate.physicalRelabel_trajectory`
- `ExtendedDynamicsCertificate.physicalRelabel_pairCollision_iff`

In `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput`, the
domain and flow modules export:

- `physicalRelabelExceptional`
- `physicalRelabelExceptional_null`
- `not_mem_physicalRelabelExceptional_iff`
- `exceptional_subset_physicalRelabelExceptional`
- `not_mem_physicalRelabelExceptional_relabel`
- `physicalRelabelExceptional_relabel_iff`
- `allExtendedCertificates_physicalRelabel_of_not_mem`
- `extendedAEFlowMapWithFallback_physicalRelabel_of_not_mem`
- `ae_allPermutations_allFallbacks_allTimes_extendedAEFlowMap_physicalRelabel`
- `ae_allPermutations_allTimes_extendedAEFlowMap_physicalRelabel`

The measure module exports
`Boltzmann.Statistical.measurableEmbedding_relabelConfiguration`,
`Boltzmann.Statistical.volume_relabelConfiguration_image`, and
`Boltzmann.Statistical.volume_relabelConfiguration_image_eq_zero`, plus
`volume_extendedAEFlowMap_image_eq_zero_physicalLabels` in the input
namespace above. The generic raw-fiber module exports
`Boltzmann.Molecule.conjugatedRawFiberEquiv` and
`Boltzmann.Molecule.ae_rawFiber_equiv_of_ae_conjugacy`.

The final transfer theorems in the input namespace are:

- `ae_allPermutations_extendedAE_rawFiber_equiv_physicalRelabel`
- `ae_allPermutations_extendedAE_rawFiber_transfer_physicalRelabel`
- `ae_allPermutations_extendedAE_rawFiber_summable_physicalRelabel`
- `ae_allPermutations_extendedAE_rawFiber_transfer_of_ae_symmetric`

Verification completed on 2026-09-16. Each of the six new modules and
the full `Boltzmann.lean` umbrella compiled with
`lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false`
at default resources. All final strict-compilation processes were reaped
with exit code 0.

The complete `bash scripts/verify.sh` process was also reaped with exit
code 0. Its full build completed 11,371 jobs. The umbrella check covered
2,715 modules, the trust audit covered 2,716 Lean files, and the layer
check covered 5,652 internal edges. The axiom audit checked 17,575
declarations, using only `Classical.choice`, `Quot.sound`, and `propext`.
Blueprint validation checked 19,728 declarations. English-documentation
and link checks passed for 24 documents and 403 local links. The examples
target was skipped by the existing script because `Boltzmann/Examples.lean`
does not exist. Generated/dependency-file cleanliness passed.

No project axioms, proof placeholders, trust bypass, or resource-limit
increases are introduced. Local full-verification and strict-umbrella
logs are under ignored `tmp/extended-physical-relabel/` as `verify.log`
and `strict-umbrella.log`. There are no remaining proof obligations in
the stated E physical relabel and fixed-query original-fiber scope;
the unchanged input boundary is described above.
