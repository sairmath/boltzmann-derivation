# Remark 4.2: closed AE separation and non-overlap task

## Delivery and integration base

Worktree: `boltzmann-worker-extended-separation`.
Branch: `worker/extended-separation-eo`.
Original base: `220ecc990bd5514155b63e835ba1158b2b93026d` (C439).
Synchronized verified mainline: `2511e59d7c4d0dabbf0b4bfc1e015ef85a3c968e` (C482).

The original Remark 4.2 task is closed under the existing explicit Alexander
input. Mainline proves arbitrary-start non-strict separation for every
genuine E certificate on one initial full-volume set. This delivery adapts
the old total-realization interface through `toAERegularityInput`. The three
old AE conclusions no longer take `ExtendedContactRegularity`. They concern
the original selected certificate, with one AE quantifier preceding every
particle pair and every starting and ending time. The original closed `D_N`
is preserved.

For pointwise statements, the adapter explicitly enlarges the original
exceptional set and proves the enlargement null. It does not assert that the
original exceptional-set complement already satisfies the strengthened
pointwise conclusions. Legacy conditional finite-horizon and original-set
lemmas remain available as sufficient conditions; their matching hypotheses
are not remaining assumptions of the AE deliverable.

Actual fixed-query collision-event encoding measurability is a separate
subsequent task, not a prerequisite for this closure. No E/O, profile, or BFK
work is repeated here.

## Proof route reused from verified mainline

1. The actual elastic law gives outgoing non-strict separation, and position
   continuity retains incoming collision values and closed endpoints.
2. `ExtendedPairSeparationNoThirdContact.lean` proves separation on the next
   collision-free interval and concatenates finitely many such intervals.
   Its deterministic geometry excludes a third particle's contact with an
   actual colliding pair. It does not require all contacts to form a matching.
3. `BareExtendedEventThirdContactExclusion.lean` proves that geometric
   exclusion on one initial full-volume set, uniformly over finite genuine
   E histories. It is an internal theorem, not a new Alexander assumption.
4. `ExtendedPairSeparationAE.lean` uses the existing Alexander input for
   selected finite histories and same-rule uniqueness. Finiteness transfers
   to every E certificate. Applying the finite theorem at every query horizon
   gives the all-certificate AE separation theorem. Starting at time zero
   gives the original non-strict non-overlap invariant.
5. The total input converts to the guarded AE input with exactly the same
   certificate. The adapter specializes the all-certificate theorem to the
   original certificate without selecting a replacement trajectory.

No fixed-time exceptions are unioned over uncountably many times. No `>=`
is replaced by `>`, no core definition changes, and no outgoing germ replaces
an actual incoming collision-time value. All finite particle carriers,
including the vacuous small-carrier cases, remain covered.

## Public theorem interfaces

Reused mainline declarations in
`Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput`:

- `ae_allExtendedCertificates_separationPreserved`
- `ae_allFallbacks_extendedAEFlowMap_separation_and_nonoverlap`

The deterministic finite theorem is
`Boltzmann.HardSphere.ExtendedDynamicsCertificate.separated_on_finite_horizon_of_noThirdContact`.
It requires actual finite collisions and the displayed actual-event
third-contact exclusion, discharged almost everywhere by mainline.

Strengthened old interfaces in
`Boltzmann.HardSphere.Proposition45AlexanderRegularityInput`:

- `extended_separationPreserved_ae`
- `extended_nonoverlap_ae`
- `extended_separation_and_nonoverlap_ae`

These take only the existing total Alexander input. Six new declarations
in the same namespace expose the enlarged exceptional set:

- `extendedSeparationExceptionalSet`
- `exceptional_subset_extendedSeparationExceptionalSet`
- `extendedSeparationExceptionalSet_null`
- `allExtendedCertificates_separationPreserved_off_extendedSeparationExceptionalSet`
- `extended_separationPreserved_off_extendedSeparationExceptionalSet`
- `extended_nonoverlap_off_extendedSeparationExceptionalSet`

The enlargement is the union of the original exceptional set with the set
where some genuine E certificate fails arbitrary-start separation. Its
nullity follows from the already proved all-certificate AE theorem; defining
the failure set supplies no premise. Pointwise corollaries hold outside this
one enlargement for all pairs and times. All public declarations are
registered exactly once in `scripts/AxiomAudit.lean` and `blueprint/lean_decls`.

## Remaining assumptions

The explicit external input is the existing
`Proposition45AlexanderRegularityInput reading context extended truncated`,
or its guarded `Proposition45AlexanderAERegularityInput` conversion. It
supplies one null exceptional set, genuine E/T certificates, same-rule
well-definedness/uniqueness, finite actual collisions on bounded horizons,
and the existing fixed-time collision nullity fields. The separation route
uses the E finite-history and uniqueness fields; the interface retains its
unused T fields without using their conclusions to prove separation.

The context retains its original dimension `d >= 2` and positive diameter.
Non-overlap preservation additionally assumes membership in the original
non-strict `D_N` at time zero. Pair separation assumes only the tested
pair's non-strict separation at its arbitrary starting time; the whole
initial configuration need not be non-overlapping.

There is no additional `ExtendedContactRegularity`, global contact matching,
BFK theorem, original-flow certificate, measurable collision-word choice,
or assumed separation/invariance conclusion. There are no new project
axioms. No conclusion at every initial state is inferred from AE data.

## Source and freezes

Locked source: arXiv:2408.07818v3. Source map: Definition 1.1 and
(1.1)-(1.3), pp. 3-4; null-set convention, p. 5; Definition 3.7, p. 27;
Definition 3.15, pp. 29-30; Definition 4.1, Remark 4.2 and Proposition 4.5,
p. 35; complete Proposition 4.5 proof, Appendix A, pp. 186-188.
See [the source audit](WORKER_EXTENDED_SEPARATION_SOURCE_AUDIT.md).

Locked PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Only `ExtendedSeparationRegularity.lean` changes in the adapter. The core
source files are unchanged from synchronized C482; their SHA256 values are:

| Module under `Boltzmann/HardSphere` | SHA256 |
| --- | --- |
| `ExtendedDynamics.lean` | `02c67765fb97f52a4cbed0327bac1532f7e45cb1a7cdf5e3adbee0f87de534dd` |
| `ModifiedDynamics.lean` | `1430bbeb7685c36304a73f8b1f1bdcd117025aeb08ab1949a159f26c30d8646d` |
| `Trajectory.lean` | `356e74f5d825df963c90a090fc03e48e9fab8b1c26569db7a629f2dd8a2b4123` |
| `RegularTrajectory.lean` | `d7704ac3e706ea4b9c258ae6517817ae469d197d11c5c3dd6dde7d7660335566` |
| `Proposition45.lean` | `d60fc970918429b39bb5c2bc8e643d09d5e97d99ab754981cc72bb34465dc839` |
| `OriginalFlow.lean` | `96f538cee597af89f4cad39fe68b61bc497a055123d37da9992815eeb0492c2d` |

## Verification

The adapted module completed strict compilation with
`lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false`,
at default resources, with reaped exit code `0`.

The closure checkpoint completed on 2026-09-16 with reaped exit code `0`
for each of the following:

- `bash scripts/verify.sh`: all ten stages passed; full build succeeded.
- Strict compilation of the adapted module and regenerated `Boltzmann.lean`.
- Strict axiom audit: 17,488 registered declarations use only
  `Classical.choice`, `Quot.sound`, and `propext`.
- Trust audit: 2,701 Lean files; umbrella: 2,700 modules;
  blueprint: 19,641 resolved declarations.
- English documentation, links, import layers, generated-file cleanliness,
  six new declarations registered exactly once in both registries, and
  `git diff --cached --check`.

The existing examples stage skipped its absent `Boltzmann/Examples.lean`
target. Generated files were staged before verification. Logs are retained
in ignored `tmp/extended-separation/verify-legacy-closure.log` and
`tmp/extended-separation/strict-legacy-closure-umbrella.log`. No resource
limit was raised; completion is recorded from reaped processes.

Independent review confirmed certificate identity, quantifier order,
enlargement nullity, and removal of supplemental AE hypotheses. No main
branch, other worker source, or shared ledger is changed.
