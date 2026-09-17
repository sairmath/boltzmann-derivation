# Residual Dirac joint compact integrals and original-coordinate transfer

## Assignment and source review

Branch: `worker/residual-dirac-compact-transfer`.
Independent worktree: `boltzmann-worker-residual-dirac-compact-transfer`.
Committed base: `3cbd722dddeb05642419aa4bc0bacc2993afeca2` (C516).
The worktree and branch were created directly at this exact commit.
All edits and builds were performed there. The main worktree and existing
core definitions were not edited. Build dependencies and caches were
copied into the independent worktree using filesystem copy-on-write,
without symlinking its build outputs to main.

The locked paper is arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
All of printed pages 64--67 were reviewed, including Definition 7.3,
Remark 7.4, every part of the Proposition 7.5 proof, and Remarks 7.6--7.7.
The source's associated coordinates integrate star-edge phases and all
real atom times. Fullness identifies the star edges with all literal
edges; it does not remove the bottom phases or empty ends. In particular,
the collision indicator in (7.15) does not assert that every fiber has
unit mass.

The uncompiled main-directory reference
`ScratchC1655Definition73ResidualDiracJointCompactIntegral.lean` was read
and independently audited. The inspected draft's SHA256 was
`41d51d19845849d656a48e29ed22294846269914ab19af1996c8650532b3356f`.
Its native-volume simplification did not compile. The delivered proof
instead transports equality of the finite enumeration explicitly through
`MeasureSpace.pi` and `volume`. The main-directory draft was not edited,
and its presence was not treated as proof verification.

## Joint compact-test integrability

`Definition73ResidualDiracJointCompactIntegral.lean` proves that every
continuous compactly supported REAL test on the original bottom tuple
and complete atom-output history is integrable for the EXISTING
`definition73ResidualDiracJointHistoryMeasure`. Its Bochner integral
equals the ordinary original-bottom-volume integral of the actual
`definition73FixedBottomResidualDiracMeasure` fiber integrals.

The input measure was already defined independently by residual Dirac
pullback with its actual Jacobian/flux density. The proof uses the existing
theorem identifying each fiber with zero or a Dirac measure at the inverse
zero coordinate. It does not assume a solution for every bottom, a
constant unit fiber mass, or a new definition of Delta.

Each section is integrable for that actual zero-or-Dirac fiber. A continuous
compact test has a global norm bound. The projection of its closed support
to the bottom coordinates is compact, and the original bottom volume is
finite on compacts. Thus the section norm integral is dominated by an
integrable constant times the indicator of that compact projection;
outside the projection the entire section vanishes. Genuine kernel
measurability and the composition-product integrability criterion give
joint L1. The Bochner composition-product theorem then gives the iterated
formula. Target integrability is proved rather than assumed.

The existing assembly uses a derived finite bottom enumeration. The
private native-volume lemma proves equality with the native enumeration
using `Subsingleton.elim` and `congrArg` through `MeasureSpace.pi`. No
alternative volume, normalization, or bottom carrier is introduced.

## Topology and original-coordinate migration

`Definition73ResidualDiracCoordinateTopology.lean` proves continuity of
both directions of the existing all-edge/history chart and the existing
full-real/star-edge chart. These maps are literal finite coordinate
projections and reindexings. The history inverse's case split depends
only on each fixed edge address, not on the input configuration.

The two new homeomorphisms reuse the exact `toEquiv` of the old measurable
equivalences. Pulling back a test by either inverse chart, or their
composition, therefore preserves continuity and compact support. Compact
support is obtained from the actual homeomorphism theorem; measurability
alone is not used to infer it. No continuity of a bottom-dependent strict
residual inverse is needed for this global coordinate step.

`Definition73ResidualDiracCompactTransfer.lean` first transfers compact
integrability and the Bochner formula to the existing scheduled all-edge
regular joint measure through the already proved inverse-history
pushforward identity. These two results require no fullness.

For a full molecule, let `H` denote the all-edge/history chart and `C`
the original full-real/all-edge chart. The exact original-coordinate test
pullback is `Q(C.symm(H.symm(bottom, outputs)))`. Its continuity and compact
support are proved, then the joint compact theorem supplies L1. The
existing definition of `definition73FullRegularAssociatedMeasure` is
literally the pushforward by `C.symm` after `H.symm`; integrability and the
Bochner integral are transported using that unchanged measure identity.
The final formula integrates the displayed pullback against every actual
residual fiber and then the original bottom volume.

The measure-integral formulas have no epsilon prefactor. A separate
corollary discharges the integrability premise of the EXISTING
`definition73FullRegularAssociatedIntegral` for compact continuous tests
and retains its exact real `definition73AssociatedEpsilonFactor`.

## Public declaration inventory

All 17 new public declarations are in `Boltzmann.Molecule` and are
registered exactly once in `scripts/AxiomAudit.lean` and `blueprint/lean_decls`.

Joint measure:

- `integrable_definition73ResidualDiracJointHistoryMeasure_compact`
- `integral_definition73ResidualDiracJointHistoryMeasure_compact`

Topology:

- `continuous_definition73AtomOutputHistoryMeasurableEquiv`
- `continuous_definition73AtomOutputHistoryMeasurableEquiv_symm`
- `definition73AtomOutputHistoryHomeomorph`
- `continuous_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv`
- `continuous_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv_symm`
- `definition73FullRealAssociatedVariablesAllEdgeHomeomorph`
- `continuous_definition73HistoryPullback`
- `hasCompactSupport_definition73HistoryPullback`
- `continuous_definition73FullRealHistoryPullback`
- `hasCompactSupport_definition73FullRealHistoryPullback`

Coordinate and functional transfer:

- `integrable_definition73ScheduledRegularJointMeasure_compact`
- `integral_definition73ScheduledRegularJointMeasure_compact`
- `integrable_definition73FullRegularAssociatedMeasure_compact`
- `integral_definition73FullRegularAssociatedMeasure_compact`
- `definition73FullRegularAssociatedIntegral_eq_iterated_compact`

## Assumptions and exact remaining scope

The general joint and all-edge results take a `RawIncidence`, its
`Definition73AtomLinearization`, `LinePathWellFormed` witness, and literal
atom branch-presentation family. The only analytic test hypotheses are
`Continuous Q` and `HasCompactSupport Q`. Every real epsilon and every
natural dimension, including zero, is retained. Empty bottom, empty atom,
and empty literal-edge carriers are not excluded. All real atom times,
including negative coordinates, remain in the domain.

Fullness is required only for the original full-real coordinate results
and their topology/functional corollaries. No Alexander input, dynamics
realization, measurable selection, unit-mass hypothesis, or target L1
premise is added. Neither convergence of a residual approximation nor
the unrestricted printed Delta is defined or assumed by this delivery.

The scope is the existing independent REGULAR residual-Dirac measures.
It does not independently establish the unrestricted Delta identity,
Proposition 7.5, prescribed-history physical-indicator identities, or
general fixed-end disintegration. It makes no assertion that arbitrary
joint Lebesgue-null modifications of a test are harmless under the
singular measure. These broader source boundaries remain as before.

## Verification

Verification completed on 2026-09-17. Each of the three new modules and
the full `Boltzmann.lean` umbrella compiled using
`lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false`
at default resources. All final strict-compilation processes were reaped
with exit code 0.

The complete `bash scripts/verify.sh` process was also reaped with exit
code 0. The full build completed 11,536 jobs. The umbrella check covered
2,880 modules, the trust audit covered 2,881 Lean files, and the import
layer check covered 6,013 internal edges. The axiom audit checked 18,252
declarations, using only `Classical.choice`, `Quot.sound`, and `propext`.
Blueprint validation checked 20,405 declarations. English-documentation
and link checks passed for 27 documents and 412 local links. The existing
script skipped the examples target because `Boltzmann/Examples.lean`
does not exist. Generated/dependency-file cleanliness passed.

All 17 new public declarations were independently matched against their
source definitions and checked to occur exactly once in both registries
and this inventory. Read-only mathematical and source reviews found no
remaining issue. There are no remaining proof obligations within the
requested compact-integral and original-coordinate-transfer scope; the
broader source boundaries above remain unchanged.

No proof placeholders, project axioms, trust bypass, or resource-limit
increases are introduced. Logs are kept under ignored
`tmp/residual-dirac-compact-transfer/` in this independent worktree,
including `verify.log`, `strict-umbrella.log`, `strict-joint-compact.log`,
and `strict-compact-transfer.log`.
