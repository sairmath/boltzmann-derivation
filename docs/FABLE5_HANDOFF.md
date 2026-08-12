# Fable 5 handoff: Boltzmann formalization

Snapshot date: 2026-08-06  
Repository: `/Users/alan/Documents/lean/Boltzmann/boltzmann`  
Branch: `main`  
Last committed checkpoint: `8c0f05f Formalize grand-canonical and collision operator definitions`

## 1. Project identity and final objective

This is an independent Lean 4 formalization of Yu Deng, Zaher Hani, and
Xiao Ma, *Long time derivation of the Boltzmann equation from hard sphere
dynamics*.

- Locked source: arXiv:2408.07818v3, 192 pages.
- Local PDF: `../paper/2408.07818v3.pdf`.
- PDF SHA-256:
  `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
- Final target: the paper's Theorem 1, in particular the original uniform
  `L1` estimate (1.18), with the printed quantifier dependencies,
  Boltzmann--Grad scaling, particle-number range, and normalizations.
- Lean and mathlib: 4.32.1.

Anderson4D is only an engineering-workflow reference. This package has its
own Lake project, namespace, mathematical architecture, blueprint, source
map, and trust audit, and it does not import Anderson4D.

The authoritative scope and fidelity requirements are in `../PLAN.md`.
Every source-facing statement must preserve the printed domains,
quantifier order, normalizations, indicators, signs, finite carriers, and
almost-everywhere qualifications. A compiling abstract proposition is not
accepted as the paper theorem unless the representation bridge has also
been proved.

## 2. Trust model

The library deliberately contains no project `axiom`, `sorry`, `unsafe`,
`partial`, or native-decision shortcut. Results imported by the paper,
notably Alexander's hard-sphere regularity input and the
Burago--Ferleger--Kononenko collision-count input, are represented as
ordinary explicit hypotheses until separately formalized.

Three different statuses must not be conflated:

1. **Encoded definition/specification**: Lean checks the type and internal
   consistency, but no inhabitant or proof of the source claim is asserted.
2. **Conditional theorem**: Lean proves the conclusion from named analytic,
   dynamical, reconstruction, convergence, or external-input hypotheses.
3. **Closed theorem**: Lean proves the source-facing conclusion without an
   unresolved paper-internal premise, except for explicitly accepted
   external results.

Several current files intentionally use structures named `Claim`,
`Boundary`, `Realization`, `Specification`, or `Input`. These make missing
mathematics visible; their mere existence is not a proof that the paper's
object exists.

## 3. Current repository snapshot

- The generated umbrella imports 242 project modules, and the trust scan covers
  243 Lean files including the umbrella.
- The current worktree is intentionally dirty and contains the active
  formalization, including generated integration changes. Do not reset or
  clean it.
- A fresh `lake build Boltzmann` succeeds with 8,898 jobs.
- `python3 scripts/check_trust.py` passes on all 243 Lean files.
- `python3 scripts/check_layers.py` passes on 242 modules and 439 internal
  import edges.
- `python3 scripts/check_axioms.py` passes for all 1,161 declarations currently
  listed in `scripts/AxiomAudit.lean`; only `Classical.choice`, `Quot.sound`,
  and `propext` occur. The current Section 5 theorems are included.
- The umbrella-import, English-only documentation, documentation-link,
  declaration-existence, and whitespace checks pass. The English scan covers
  15 documents, the link scan covers 15 documents and 10 local links, and the
  blueprint declaration check resolves 3,311 indexed declarations.
- `scripts/verify.sh` passes its build and semantic/audit gates through step
  9. Step 10 reports that `Boltzmann.lean` and `blueprint/lean_decls` differ
  from Git `HEAD`, as expected for the intended uncommitted generated
  integration changes. This is a clean-baseline worktree check, not a Lean
  compilation, trust, axiom, or semantic failure.

## 4. Implemented mathematical layers

### 4.1 Hard-sphere and measure foundations

The project has exact finite-dimensional phase spaces, labeled
configurations, the non-overlap domain, product Lebesgue measure conventions,
the collision map, and fixed-normal measure preservation. It proves the
collision algebra used by the paper: momentum and kinetic-energy
conservation, incoming/outgoing sign reversal, involutivity, symmetry,
continuity, measurability, pushforward invariance, and integral
change-of-variables statements.

The trajectory layer separates incoming left-continuous velocities from
outgoing right limits, collisions from overlaps, discreteness from finite
collision counts, and ordinary from modified dynamics. Original-flow
existence/uniqueness and collision-count results retain their external-input
boundaries rather than being installed as axioms.

Primary files:

- `Boltzmann/Basic/PhaseSpace.lean`
- `Boltzmann/Basic/Measure.lean`
- `Boltzmann/HardSphere/Collision.lean`
- `Boltzmann/HardSphere/CollisionMeasure.lean`
- `Boltzmann/HardSphere/Trajectory.lean`
- `Boltzmann/HardSphere/OriginalFlow.lean`
- `Boltzmann/HardSphere/CollisionQuotient.lean`

### 4.2 Grand-canonical and kinetic definitions

Equations (1.6)--(1.11) are represented with the vacuum sector, activity,
the external `1/N!` sector coefficient, non-overlap restriction, original
flow pushforward, and the exact rescaled factorial correlation. The initial
and evolved total masses are proved under the stated regular-flow data.

Equations (1.13)--(1.14) use the full unit sphere, unnormalized surface
measure, positive-part collision kernel, and separate gain/loss integrals,
with no silent `1/2` or diameter factor. Equation (1.15) still has an
explicit ball-versus-cube localization ambiguity and is not frozen.

Primary files:

- `Boltzmann/Statistical/GrandCanonical.lean`
- `Boltzmann/Statistical/HardSphereEvolution.lean`
- `Boltzmann/Statistical/Correlation.lean`
- `Boltzmann/Kinetic/CollisionOperator.lean`

### 4.3 Molecule combinatorics and associated operators

The finite identity-preserving molecule core represents atoms, ports, edge
forms, parallel bonds, particle lines, oriented line traversals, maximal
ov-segments, layers, roots, initial links, parent reachability, clusters,
recollision ranks, label equivalence, carrier isomorphisms, O-deletion and
O-creation, submolecules, and topological reductions. Empty ends and empty
particle lines are retained explicitly.

Definitions 3.18--3.23 and all five Definition 3.20 families have
source-facing representations. The associated transport and molecule
integrals keep their time shift, O-atom parity, epsilon powers, initial-link
factor, coordinate split, and convergence data visible. Proposition 3.25
and equations (3.14)--(3.20) are encoded as conditional interfaces; this is
not yet a closed proof of Proposition 3.25.

Important unresolved bridges include:

- full Remark 3.9 existence and uniqueness of C-molecule reductions;
- the history-locality/outgoing-germ bridge in Definition 3.17;
- carrier renumbering between associated and ordinary topological
  reductions;
- canonical carrier-level O-surgery constructors and relevant existence
  results;
- finite enumeration and convergence witnesses used by Proposition 3.25.

Primary directory: `Boltzmann/Molecule/`.

### 4.4 Truncation, correlations, and the current Section 5 layer

Definitions 4.1, 4.3, 4.6, and 4.8 and Propositions 4.5 and 4.7 have explicit
interfaces. Equations (4.11), (4.13), and (4.16) are proved from named
comparison, integrability, and summability inputs. Equations (4.9)--(4.18)
retain the distinction between nonnegative `ENNReal` correlations and signed
real error series.

The following Section 5 items are present:

- Definition 5.1 and equation (5.1): particle-subset partial dynamics,
  ambient extension, fiber-sum operators, and disjoint products.
- Definition 5.3, Footnote 7, and Remark 5.4: truncated molecule events,
  cross-collision noninteraction, edge noninteraction, and the natural
  overlap upper bound. Clause (3b) uses existence of a rejected
  pre-collisional time and does not add a first-time condition.
- Definition 5.14 and Remark 5.15: root descent through the complete atom
  set, including the equality case for an empty line.
- Lemma 5.5, equations (5.2)--(5.6): exact conditional finite and operator
  identities over duplicate-free unordered component families, with all
  reduction, almost-everywhere, reconstruction, support, first-event, and
  summability premises exposed.
- Lemma 5.6 and equation (5.7): a concrete componentwise flow framework and
  a proved operator factorization from explicit almost-everywhere,
  continuation, realization, support, and summability hypotheses.
- Definition 5.7: exact deleted-cluster, reconstruction, joined-edge, overlap
  schedule, and representative carriers, including empty clusters. The exact
  equation-(5.10) product and its `= 1` characterization are proved at an
  explicit physical geometric boundary whose realization is not yet
  constructed universally. The signed and unsigned operator algebra,
  associated-transport bridges, one-O-atom creation carriers, and
  carrier-exact variable renaming are also present.
- Proposition 5.10, part 4: an exact rooted and capacity-truncated graph
  construction instantiated on the base molecule's complete
  possible-overlap carrier, with both forbidden-set cases, all six page-47
  clauses, both directions of (5.20), equations (5.21)--(5.24), the exact
  finite index split underlying (5.27), and graph/component transfer for every
  supplied creation trace. The conditional physical form of (5.27) now uses
  full singleton component restrictions, exact transported source edges and
  line labels, and support-dependent Definition-5.3 contexts to prove both
  pointwise and multiplication-operator forms. Exact retained/discarded
  component, cluster, and particle-line carriers are constructed without a
  standalone molecule.
- Proposition 5.10 creation/deletion transport: every supplied trace reverses
  to an exact all-O deletion back to the fixed base C-molecule. Its deletion
  sites are exactly the target O-atoms, its full-line equivalence agrees with
  creation ancestry, and it preserves physical labels. Target-cluster
  particle counts are exactly the corresponding base-component line counts.
  Exact C-skeleton bond-multigraph transport also proves the corresponding
  recollision equality while retaining loops, parallel bonds, and empty
  carriers.
- Whole-component extraction foundation: `ComponentRestrictionRealization`
  gives exact atom, edge, port, full-line, internal-link, layer, endpoint, and
  traversal transport for a supplied standalone restriction, including
  atom-free lines. It deliberately asserts neither target existence nor the
  extra label, component, and cross-initial-link coherence needed to identify
  the retained/discarded pair in equations (5.25)--(5.28).
- Definition 3.20 and Definition 5.7 at one layer: a canonical exact-carrier
  bridge, including the printed no-initial-link condition present only in the
  Definition-3.20 `T` class and the exact `T^err` creation characterization.
- Equation (5.29): in the regular selection case, the exact artificial
  operator, `AL'(F)` noninteraction product, parity sign, support-dependent
  Definition-5.3 contexts, and common ambient/retained coordinate transport at
  an explicit retained-molecule extraction boundary.
- Equation (5.17): exact signed-series reindexing through the equation-
  (5.25)/(5.26) pair carrier, disjoint regular/error splitting, retained-
  representative fiber collapse, literal ambient-complement carriers, the
  physical complementary partial-flow operator, cap-locked finite regular and
  error expansion boundaries, exact active-subset family/molecule carrier
  transport, and a conditional retained-only assembly. The global `O_1`
  consequence keeps majorant-family summability explicit.

Primary files:

- `Boltzmann/HardSphere/PartialDynamics.lean`
- `Boltzmann/HardSphere/InteractionIndicators.lean`
- `Boltzmann/HardSphere/TruncatedCorrelation.lean`
- `Boltzmann/HardSphere/ClusterExpansion.lean`
- `Boltzmann/HardSphere/PenroseMolecules.lean`
- `Boltzmann/HardSphere/ExactPenroseClusters.lean`
- `Boltzmann/HardSphere/ExactPenroseEquation510.lean`
- `Boltzmann/HardSphere/ExactPenroseEquation527.lean`
- `Boltzmann/HardSphere/ExactPenroseEquation529.lean`
- `Boltzmann/HardSphere/ExactPenroseEquation517Series.lean`
- `Boltzmann/HardSphere/ExactPenroseEquation517RetainedFibers.lean`
- `Boltzmann/HardSphere/ExactPenroseEquation517PhysicalCarriers.lean`
- `Boltzmann/HardSphere/ExactPenroseEquation517ComplementExpansionBoundary.lean`
- `Boltzmann/HardSphere/ExactPenroseEquation517ErrorExpansionBoundary.lean`
- `Boltzmann/HardSphere/ExactPenroseEquation517ConditionalAssembly.lean`
- `Boltzmann/HardSphere/ExactPenroseEquation517SubsetLocalEquation56.lean`
- `Boltzmann/HardSphere/PartialToMoleculeOperatorBridge.lean`
- `Boltzmann/HardSphere/RootedPenroseEquation528Equation510Bridge.lean`
- `Boltzmann/HardSphere/RootedPenroseEquation528PrescribedBridge.lean`
- `Boltzmann/HardSphere/ExactDefinition57Definition320Bridge.lean`
- `Boltzmann/HardSphere/PenroseOperatorBridge.lean`
- `Boltzmann/HardSphere/RootedPenroseCreationTrace.lean`
- `Boltzmann/HardSphere/RootedPenroseCreationClassification.lean`
- `Boltzmann/HardSphere/RootedPenroseCreationDeletion.lean`
- `Boltzmann/HardSphere/RootedPenroseCreationClusterCounts.lean`
- `Boltzmann/HardSphere/RootedPenroseRetainedCarrier.lean`
- `Boltzmann/HardSphere/RootedPenroseMolecule.lean`
- `Boltzmann/Combinatorics/RootedTruncatedPenrose.lean`
- `Boltzmann/Combinatorics/RootedTruncatedPenroseFiber.lean`
- `Boltzmann/Combinatorics/RootedTruncatedPenroseFiberReverse.lean`
- `Boltzmann/Combinatorics/RootedTruncatedPenroseReverse.lean`
- `Boltzmann/Combinatorics/RootedTruncatedPenroseBridge.lean`
- `Boltzmann/Molecule/DeletedClusters.lean`
- `Boltzmann/Molecule/DeletedClusterGraph.lean`
- `Boltzmann/Molecule/DeletedClusterGraphComponents.lean`
- `Boltzmann/Molecule/ComponentRestriction.lean`
- `Boltzmann/Molecule/ExactDefinition320.lean`
- `Boltzmann/Molecule/ExactDefinition320TError.lean`
- `Boltzmann/Molecule/OCreationDeletedClusters.lean`
- `Boltzmann/Molecule/OCreationDeletedClusterGraph.lean`
- `Boltzmann/Molecule/RootDescent.lean`

## 5. Exact active frontier and known correctness risks

### 5.1 Lemma 5.5, equations (5.2)--(5.6)

`ClusterExpansion.lean` now proves all five displayed identities. Equation
(5.2) uses an explicit unique bounded C-reduction claim and an exact finite
enumeration. Equations (5.3)--(5.5) preserve the source's almost-everywhere
and support qualifications and isolate the first-cross-event bridge. Equation
(5.6) sums over a duplicate-free enumeration of unordered component families
and applies the concrete component-product dynamics; it introduces no
ordering factorial or duplicate canonical ordering.

These are conditional source-facing theorems, not unconditional dynamics
existence results. The unique reduction, standalone component realizations,
representative support transfer, first-cross-event comparison, and signed
fiber summability remain explicit premises and should be audited against the
paper rather than inferred from the theorem names.

### 5.2 Definition 5.7(1) and equation (5.10)

`DeletedClusters.lean` and `DeletedClusterGraph.lean` now provide the exact
source carrier: raw edges are quotiented by the connectivity that survives
deletion of every O-atom, and every original O-atom is an auxiliary-graph
edge between the owners of its two serial branches. This retains isolated
empty ends, C-free branches, loops, and parallel O-atoms.

`ExactPenroseEquation510.lean` supplies the source-facing replacement. Its
cluster reconstruction family is indexed by `Definition57ExactCluster`, its
joined-edge carrier is multiplicity-free, and its certified overlap schedule
retains literal O-atom identities for physical time ordering. The
equation-(5.10) product and its `= 1` characterization are exact relative to
`Definition57ExactEquation510CarrierBoundary`.

The newer equation-(5.10) modules split this certified product into the
reconstructed-cluster multiplier and the joined-pair/order middle. They prove
that all reconstructed cluster supports cover the exact ambient support and
that the complete middle depends only on those retained coordinates. The
full-reduction schedule implies the paper's literal `1_prec` order, but the
converse or redundancy of its additional reduction data on the support of the
other factors is not proved. Thus the current product is exact for the
certified boundary indicator, not yet unconditionally for the literal printed
`1_prec` factor.

The remaining distinction is theorem status, not carrier fidelity: the files
do not construct the geometric reconstruction or dynamics contexts for every
molecule. Those fields remain an explicit realization boundary, and the open
literal-order converse must not be mistaken for an unconditional equivalence.

### 5.3 Definition 5.7(2), equations (5.11)--(5.15)

`PenroseOperatorBridge.lean` currently proves:

- the one-layer Definition 3.22 transport duration is exactly `tau`;
- a concrete real-linear modified-flow transport from universal signed-fiber
  summability;
- pointwise equality of the algebraic signed/unsigned operators with the
  existing associated transport operators.

`ExactPenroseEquation529.lean` now constructs the paper's artificial Penrose
operator in the regular selection case at an explicit retained-molecule
boundary. It proves the exact `AL'(F)` noninteraction product,
`(-1)^|M|_O = (-1)^|F|`, right-to-left composition order,
coordinate-expanded associated transport, and the pointwise zero-one product
error estimate. Definition-5.3 contexts are required only when both
reconstructed cluster events hold; interaction and noninteraction are
totalized by `False` and `1` off support. Equations (5.12)--(5.13) remain
properties/specifications rather than proved transport bounds because
positivity or domination of the associated transport has not been supplied.
Carrier-level disconnected union in (5.14) remains conditional on its exact
realization boundary. Equation (5.15) now has a carrier-exact configuration
equivalence, renamed-function formula, and conjugacy statement induced by a
complete `MoleculeDataIso`; it is no longer an arbitrary phase-renaming input.
The retained molecule in (5.29) is deliberately separate from the full
creation target `M_F`; constructing it by discarding root-free components is
still open.

Equation (5.13) now uses `Definition57CanonicalJoinableEdgePair`: the first
edge is on the particle line with the smaller physical label. Hence every
valid cross-line unordered possible overlap occurs once, same-line pairs are
excluded, and no factor of two is introduced. The retained ordered-pair type
is marked as a legacy audit carrier and is not the source summation domain.

### 5.4 Definition 5.7(3) and its relation to Definition 3.20

`ExactPenroseClusters.lean` defines source-exact representative conditions
for `F_Lambda` and `F_Lambda^err`. Cluster particle counts use exact line
fibers; recollision counts use the literal post-deletion C-bond multigraph;
component cluster counts include empty clusters; and the forest clause uses
the intrinsic deleted-cluster graph. `PenroseClasses.lean` now quotients
these corrected representative subtypes for Definition 5.11.

`ExactDefinition320.lean` migrates the Definition-3.20 layer clusters and
auxiliary graphs to the exact edge-based carriers, including C-empty lines.
`ExactDefinition57Definition320Bridge.lean` then proves the canonical
one-layer cluster, component, bond-graph, particle-count, recollision-count,
and forest equivalences. The source predicates differ literally: Definition
3.20's `T` class requires no initial links, while Definition 5.7's `F` class
at `s = 1` does not. The bridge exposes this condition and proves the exact
combined equivalence. `ExactDefinition320TError.lean` gives the exact
one-O-creation characterization of `T^err`.

### 5.5 Proposition 5.10 and the Penrose construction

`Combinatorics/PenroseExpansion.lean` proves the finite algebra behind
(5.19), the exact fiber description (5.20), allowed-set factorization, and a
generic regrouped form of (5.23). It deliberately assumes a
`PenroseMapSpecification`.

The new rooted/truncated modules remove that abstract map premise at the graph
level. They formalize the exact page-47 selection, the two truncation cases,
all six forbidden-edge clauses, component and distance reconstruction, and
the Case-2 final selected edge. They prove every output is a forest and prove
both directions of (5.20). `RootedTruncatedPenroseBridge.lean` consequently
derives (5.23) for the concrete rooted selection; its certificate stores only
the numerical condition `2 <= Lambda`, not a forest theorem or fiber axiom.

`RootedPenroseMolecule.lean` now supplies the static molecule-level adapter.
Its base cluster carrier is canonically equivalent to the exact deleted
clusters of the fixed C-molecule. Its edge type contains every unordered
cross-component source-edge pair exactly once. The installed order is the
printed lexicographic order on the two particle labels followed by the two
descendant-to-ancestor edge positions. The root carrier is the externally
fixed literal `[s]`, embedded into `[N]`; it is not the base molecule's
intrinsic root-line set. The specialized forest theorem and equations (5.20)
and (5.23) are proved on this carrier.

`OCreationDeletedClusters.lean` proves exact cluster transport through one
certified O-creation, and `OCreationDeletedClusterGraph.lean` proves that the
inserted auxiliary edge has precisely the two selected source cluster owners
as endpoints. The Figure-6 boundary in `OSurgery.lean` now includes
`free/free -> emptyEnd`.

`RootedPenroseCreationTrace.lean` defines the dependent `G`-tracked chain. For
every supplied trace, it proves a canonical O-atom/selected-edge equivalence,
the exact endpoint law, and a concrete auxiliary-graph isomorphism with
`graphAt G`. The canonical schedule here is only the finite combinatorial
enumeration of selected possible-overlap indices; it is not equation (5.10)'s
certified physical overlap-time schedule. The file does not yet prove that a
certified O-creation trace exists for every selected forest.

`DeletedClusterGraphComponents.lean` identifies auxiliary-graph components
with complete molecule components, including empty ends, loops, and parallel
edges. `RootedPenroseCreationClassification.lean` transfers the exact forest
condition and the Case-1/Case-2 component bounds to every trace target.
`RootedPenroseRetainedCarrier.lean` defines the exact retained/discarded
component, all-O-deleted-cluster, and particle-line carriers, preserving empty
clusters and atom-free lines. It proves that every retained component contains
a line with external physical label in `[s]`, explicitly without asserting
intrinsic root-line status; every selected O-atom is retained; discarded
component cluster fibers are singleton; and the Case-1/Case-2 bounds persist.
`RootedPenroseMolecule.lean` also proves equations (5.21)--(5.24) and the
finite interaction-index split underlying (5.27).

`ExactPenroseEquation527.lean` upgrades that split to a conditional physical
statement. Every standalone component is related to the exact singleton base
component by a complete `ComponentRestrictionRealization`; the paper's source
edge is mapped by the restriction edge equivalence, not replaced by an
arbitrary edge on the same particle line. Physical line labels are transported
explicitly. Conditional Definition-5.3 contexts give literal interaction and
noninteraction factors on simultaneous component support, while `False`/`1`
totalization yields total pointwise multipliers and the exact multiplication-
operator composition. Inhabitants of this restriction/context boundary are
not constructed universally.

The retained/discarded restriction interface packages supplied standalone
molecules and proves their exact incidence, label, deleted-cluster,
recollision, auxiliary-graph, sign, and representative properties. It also
constructs a local equation-(5.26) split witness. A later carrier audit found
that the current unrestricted global equation-(5.26) boundary is not merely
unproved: a one-layer base with an initial link crossing the retained and
discarded complete-component partition makes `initialLinkPartition`
impossible. The compiled counterexample is `tmp/CarrierAudit.lean`.

The installed faithful physical carrier for Sections 5.1--5.2 imposes
`linkCount = 0`. Topological reduction does not read initial links,
equations (5.2)--(5.31) contain no initial-link factor, and initial links enter
separately in Proposition 5.18. O-creation and component restriction preserve
the condition. The old unrestricted boundary is therefore only a conditional
audit interface, not the paper's physical bijection. Equation (5.25) uses the
installed extensional quotient by isomorphisms preserving every physical
particle label; Definition-3.3 equivalence is too coarse because it preserves
only root labels.  Exact final-O-atom bottom-edge ancestry, deletion edge-map
naturality, and selected-forest coherence now prove this paper-facing
extensional equation-(5.25) boundary unconditionally.

The equation-(5.28) carrier bridge is deliberately narrower than the printed
identity. It reindexes the certified equation-(5.10) middle by the selected
forest, derives retained-coordinate locality, and proves a conditional
regular-family regrouping using Definition-5.1 partial-flow factors. The
bridge now includes full singleton component restrictions and physical
line-label compatibility for every retained and discarded indexed component,
so any supplied bridge physically aligns all displayed factors. It does not
prove the initial `S_{M_F} o 1_{M_F}` equality and does not cover the error
family. `PartialToMoleculeOperatorBridge.lean` proves the required
Lemma-5.6 identification for one localized component only after the exact
Definition-5.3 indicator and under explicit summability for both flows; bare
flows are not equated. `RootedPenroseEquation528PrescribedBridge.lean`
assembles those equalities over arbitrary ordered lists. Its final theorem is
`definition510Equation528_regularDefinition317Regrouping`, specialized
to `definition56Definition317ExtensionInvariantComponentPrescriptionPredicates`
for explicit Definition-3.17 C-molecule component contexts. Each entry
contains the literal governing equality and the strongest available
extension-invariance certificate. Because the retained molecule may contain
O-atoms, the theorem separately takes a `GeneralMoleculePrescriptionContext`
and a proof of
`definition317ExtensionInvariantGeneralMoleculePrescriptionPredicate` for the
retained associated dynamics; this contains the literal general governing
equality and transported extension invariance. Both context families are
oracle-bearing explicit boundary data. Their construction, all extension-
invariance witnesses, the retained strengthened-predicate proof, Lemma-5.6
`flowBridge`, summability and both Fubini orders, retained-transport
compatibility, and the carrier-bridge inhabitant remain assumptions.

The certified-versus-literal `1_prec` gap and the initial and error-family
parts of (5.28) remain open.

### 5.6 Equation (5.17): exact conditional retained-series assembly

`ExactPenroseEquation517Series.lean` defines pointwise summability for the
signed Definition-5.7 operator families and the pointwise operator lifting of
Definition 1.6(7)'s `O_1` relation. The concrete physical source now
uses paper-root source and created subtypes, reindexes through the proved
equation-(5.25) extensional boundary, and extends the paper-root created
family by zero before the unconditional equation-(5.26) pushforward.  On the
exact paper-root realized range, the pair operator is the unique paper-root
created operator; off that range it is proved equal to zero.  Consequently no
broad root-marker multiplicity occurs in the concrete equation-(5.17)
family. The resulting broad pair family still splits into the disjoint
regular and error branches.

`ExactPenrosePhysicalEquation517PaperRootSupport.lean` performs that split on
the exact range rather than on the broad printed carrier.  It defines realized
regular/error pairs, their retained images and genuine complement fibers,
proves the source series equals the realized regular plus error series, and
identifies the legacy broad branch and supported complement sums with these
honest support sums.  Unsupported broad regular complement series and
retained actual-error operators vanish.  The existing broad retained/fiber
APIs remain valid for generic consumers.

`ExactPenroseEquation517RetainedFibers.lean` proves exact equivalences from
each pair branch to a retained representative and its discarded-complement
fiber. Pair-family summability already transports through this equivalence
and supplies the sigma-series interchange, so the collapse boundary stores
only the per-retained inner-series identity; it does not duplicate Fubini or
summability assumptions.

The carrier modules prove that the discarded molecule's particle set is the
literal complement of the retained particle set inside the original `Fin N`
ambient carrier. The physical complementary map is
`definition51ExtendedPartialFlowMap` on that subset and therefore freezes the
retained coordinates. Relabeling to `Fin (card lambda)` without a complete
dynamical conjugacy would be invalid and is not used.

`ExactPenroseEquation517SubsetLocalEquation56.lean` formalizes bounded
one-layer C-molecules on an arbitrary literal active subset, unordered
component families covering exactly that subset with `k <= active.card`, and
an exact finite equivalence from family indices to active molecules. On the
retained complement, these molecules are exactly the discarded fiber. A
cap-locked subset-local expansion therefore constructs the complement
equation-(5.6) boundary by finite reindexing. The expansion still assumes its
physical family blocks, universal summability, and operator identity.

`ExactPenroseEquation517SubsetLocalLemma56.lean` adds an exact one-based
indexing tied to the selected unordered family, the two local Lemma-5.6
conditions, the almost-everywhere reduction claim, and the two pointwise flow
bridges. These imply only the trajectory-map half of equations (5.7)--(5.8);
the AE field is not used to claim a pointwise reduction equivalence.
`ExactPenroseEquation517SubsetLocalDefinition317.lean` fixes every generic
component predicate definitionally to an explicit Definition-3.17 context,
with a separate extension-invariant specialization. It constructs no context,
oracle, or certified dynamics.

`ExactPenroseEquation517SubsetLocalEmpty.lean` proves that the empty active
flow, both zero-component products, and the full-retained complementary flow
are identity maps with universally summable fibers; the corresponding
physical operators are identities where stated.
`ExactPenroseEquation517SubsetLocalEmptyCarrier.lean` constructs the literal
empty one-layer C-molecule and genuine zero-member unordered and indexed
families. It proves existence only. The remaining localized obligations are
the supported-density operator equality in (5.7), support transfer, the typed
Definition-5.3 family block, nonempty physical family realization, and the
subset-local equation-(5.6) identity.

The regular and error expansion-boundary modules lock the truncation caps to
`parameters.Lambda/Gamma` and use duplicate-free finite enumerations of the
discarded fiber. The regular boundary preserves the printed operator order
`penroseBlock.comp complementFlow`. The error boundary retains the actual
error operators, builds the unsigned physical majorant, and lifts finite
termwise `O_1` domination without assuming positivity that has not been
proved.

`definition510Equation517_conditionalPhysicalRetainedAssembly` derives pair,
branch, and retained-family summability from source summability and proves
the exact conditional identity

```text
source series = regular physical-retained series
              + retained actual-error series.
```

This theorem is not the completed Proposition 5.10 identity.  The global
paper-facing equation-(5.25) boundary is proved, and no broad equation-(5.26)
boundary is needed for the concrete series.  The remaining construction
obligations are the source family's created-operator/allowed-factor data,
support-aware identification of each realized singleton regular term with the
Penrose/complement block, domination of the supported error terms, and every
physical subset-local equation-(5.6) inhabitant with its localized
AE/support/block data. The
conditional assembly already has the exact theorem
`definition510Equation517_conditionalPhysicalRetainedAssembly_atTau`.
The separate global error-series `O_1` theorem additionally
requires pointwise summability of the retained physical-majorant family and
must not be described as the paper's termwise `O_1` notation.

`ExactPenrosePhysicalEquation517PaperRootSupportedFactorization.lean` now
isolates the smaller concrete boundary.  Minimal regular data identify each
supported pair term with a finite supported discarded-block factorization;
minimal error data provide termwise `O_1` only on the realized error fiber.
These yield a supported majorant and a broad zero-extended regular aggregate.
Optional regular/error `FullFlowBridge` structures separately carry universal
complement-flow summability and the supported equation-(5.6) identity needed
for the paper-shaped full-flow endpoint.  Neither bridge is constructed from
support, and the module proves no full equation-(5.6) expansion, positivity,
countability, or permutation-orbit coverage.

`Proposition512Equation536PhysicalActualErrorPaperRootSupport.lean` is the
downstream bridge to a literal normalized no-link actual-error sector.
Normalization together with the no-link condition does not imply source- and
tail-count-dependent membership in the realized retained image.  That exact
premise remains explicit; the corresponding source actual-error operator is
zero when it fails.  Keeping this bridge separate prevents the support-only
factorization module from importing equation-(5.38) consumers.

The concrete support-aware adapters are now present.  Equation (5.37) uses
`Proposition512Equation537PhysicalPaperRootRealizedSourceTailReindexing.lean`
for the exact realized tail carrier and equivalence,
`Proposition512Equation537PhysicalPaperRootRealizedIntegralReindexing.lean`
for a three-field `L1` boundary containing only realized-carrier countability,
term integrability, and integrated-norm summability, and
`Proposition512Equation537PhysicalPaperRootSupportedRegularSourceFactorization.lean`
for the integrated `supportedFactorizedOperator` endpoint.  No broad analytic
premise, `FullFlowBridge`, equation-(5.6) identity, covariance, orbit theorem,
or factorial collapse is hidden in this stack.

For equation (5.38),
`Proposition512Equation536PhysicalActualErrorPaperRootMajorant.lean` supplies
the thirteen-name supported and honestly zero-extended majorant core plus an
explicit realized-support/full-flow sector adapter.  Full flow remains
separate from the minimal majorant and is required only when entering the
existing sector API.  The orbit-support theorem reapplies the all-tail support
family to each concrete permuted representative instead of deriving support
by covariance.  The legacy post-`L1` assembly retains the support-injective
physical bridge; the preferred Tonelli assembly removes global support
injectivity through its multi-preimage bridge.  Both assemblies still store
realized support, paper-root majorants, full-flow data, the relevant bridge,
chart equality, tail integrability, and nonroot integral-series interchange.
They are adapters, not proofs of those inhabitants, positivity, coverage, or
final Proposition-5.12 closure.

### 5.7 Equations (5.35)--(5.39) and conditional equation (5.33)

`Proposition512Equation535RealCorrelation.lean` proves the real signed form
of equation (5.35), including the positive current layer and literal
`PaperConfiguration` coordinates. The conversion from the nonnegative
Section-4 correlation is conditional on
`Definition48GrandCanonicalPositiveSignedCompatibility` and
`Definition48Equation535RealCorrelationBoundary`. The latter requires
integrability of every fixed-root signed tail slice and summability of the
real factorial series. These are genuine analytic hypotheses, not consequences
of global sector integrability.

`Proposition512Equation537Factorial.lean` proves the binomial/factorial
coefficient in both multiplication orders. It represents the printed
`n - m + s` by `n - (m - s)` in `Nat`; direct `(n - m) + s` would truncate at
the wrong intermediate point. Under `s <= m` and `m - s <= n`,
`definition537_nonrootComplement_cast_eq_paperExpression` proves that the
chosen natural complement has exactly the printed value after coercion to
`Int`.

`Proposition512Equation538PostL1Series.lean` defines the genuine convergent
post-L1 signed factorial tail series. Its inverse epsilon-rescaling theorem,
preceding-layer forms, and paper-coordinate forms recover the preceding
truncated correlation with the exact factor printed after the L1 step. The
molecule theorem
`definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_paperCoordinates`
then matches the outer root rescaling to
`associatedIntegralEpsilonFactor`. This module begins only after the tail has
already been reindexed and the complementary flow has already been collapsed
by L1 invariance. It proves neither operation and does not establish the
pre-collapse equation (5.38).

`Proposition512Equation533Parameters.lean` connects the Section-4 current
target and preceding snapshot to the current Definition-5.7 caps, layer
`i + 1`, and positive width. Its theorem
`definition533_epsilon_prefactors_mul_eq_associatedIntegralEpsilonFactor`
uses the literal root-label condition to prove the exact equation-(5.39)
epsilon factor.

`Remark513Equation532ClasswiseDomination.lean` proves the representative and
Definition-5.11 classwise inequalities from a signed Penrose equation-(5.32)
term to the unsigned upper term. Equation (5.12), chart compatibility,
integrability, realization naturality, density covariance, and positive
epsilon remain explicit. These theorems do not control the actual `Err` in
equation (5.33); they control a signed Penrose error-class term only.

The actual residual is kept separate in
`Proposition512Equation533ActualErrorOrbit.lean` as
`Definition512Equation533IntegratedActualErrorOrbit`. Given explicit
orbitwise domination, upper-orbit summability implies actual-orbit
summability, and the actual sum is bounded by the direct unsigned
Definition-5.11 error-class `tsum`. The orbit is supplied data: its concrete
equation-(5.17) `O1` provenance is not constructed in that module.

Finally, `Proposition512Equation533Conditional.lean` defines
`Definition512Equation539IntegratedBoundary` and proves
`definition512Equation533_of_integratedBoundary`. The theorem uses the
Section-4 target and preceding snapshot, current caps and layer, the regular
physical equation-(5.32) class term flattened through
`definition511FEquation532PhysicalSignedTerm_equation534_orbitSum`, and the
actual `O1` residual. It yields both displayed statements of equation (5.33)
only from the full integrated equation-(5.39) identity and explicit equation-
(5.15), physical-chart, density, realization, naturality, integrability,
domination, and regular/upper summability hypotheses. It never substitutes
the signed Penrose error class for the actual residual.

Proposition 5.12 is not closed. The concrete frontier is the equations-
(5.36)--(5.39) bridge: equation-(5.17) provenance for the actual orbit,
physical identification of its terms with the full-flow series, concrete
subset and grand-canonical reindexing, use of the fixed-slice L1 theorem
inside the retained projection fibers, Fubini, and construction of every
analytic, naturality, integrability, domination, and summability inhabitant.

### 5.8 Current-layer transport, strict retained fibers, and fixed-slice L1

`Proposition512Equation536CurrentLayerBridge.lean` proves a carrier-exact
conjugacy between the Section-4 zero-based current-layer transport and the
literal one-based Section-5 full flow. Its fiber equivalence transfers the
Proposition-4.5(4) signed summability witness and identifies the flow
operators. `Definition512CurrentLayerPartialSectorCompatibility` keeps full
flow agreement and agreement on every selected particle subset as separate
obligations. The corresponding partial-flow operator bridge is available for
each selected subset. These declarations do not apply equation (5.17).

`Proposition512SubsetConfigurationMeasure.lean` equips the canonical full,
selected, complementary, and selected/complement split carriers with
measurable equivalences. The full and block reindexings, split, and merge maps
preserve the exact product phase measures, with integrability and integral
transport corollaries. This is the measure-theoretic carrier layer needed by
the L1 argument; it is not a product Fubini theorem.

`Proposition512Equation536CurrentSignedSector.lean` specializes the conjugacy
to the exact preceding signed sector density. It rewrites one fixed `(s,n)`
tail integral from equation (5.35) as a Section-5 full-flow operator and
transfers the fixed-tail integrability premise.
`Proposition512Equation536GrandCanonicalFullFlow.lean` packages a compatible
Definition-5.3 realization in every particle sector and performs the same
substitution termwise throughout the grand-canonical equation-(5.35) series.
The rewritten summand family has genuine `Summable` and `HasSum` theorems
inherited from `Definition48Equation535RealCorrelationBoundary`. No
integral/series exchange, equation-(5.17) expansion, or equation (5.36) is
claimed.

`ExactPenrosePhysicalEquation517RetainedFibers.lean` defines the strict
physical retained quotient with separate regular and literal
`F_Lambda^err` branches. A strict pair class is canonically equivalent to its
retained quotient class together with the actual fiber of the quotient-level
projection. Consequently, each pointwise-summable regular/error pair-operator
series has an exact iterated sigma-`tsum` form. This construction deliberately
does not choose a raw representative, introduce an independent discarded
quotient, or collapse a projection fiber to a retained-only term.

`Proposition512Equation537PhysicalTailSubsets.lean` descends the retained
physical label set, root-label set, and particle count to the strict quotient.
For ambient size `s + n`, its canonical nonroot tail subset of `Fin n` maps
back exactly to `p(M) \ [1,s]`, has cardinality `|M|_p - s`, and belongs to
the required `powersetCard` family. The module compiles, but it proves no
equivalence with normalized molecule orbits and no constancy of physical
operator terms.

`Proposition512Equation537SubsetNormalization.lean` proves the exact
fixed-cardinality powerset count and combines it with the already audited
factorial arithmetic. The subset sum collapses only under the explicit
`Definition537SubsetTermConstant` premise. Fable5 should therefore reject any
interpretation of this theorem as having established physical relabeling or
permutation invariance for the equation-(5.17) integrand.

`Proposition512PartialFlowFiberBridge.lean` identifies the full extended-flow
fiber with the selected partial-flow fiber and identifies the corresponding
full, ambient, and fixed-complement slice operators.
`Proposition512Equation538ComplementFlowL1.lean` combines that result with the
measure-preserving carrier bridge and Proposition 4.5(4). It proves integral
preservation for each explicitly integrable fixed slice under explicit
full-fiber summability and current-layer compatibility, including the exact
equation-(5.17) complement subset `[N] \ p(M)`.

`Proposition512Equation538ConfigurationFubini.lean` applies Bochner Fubini to
the exact selected/complementary product measure. Under explicit
integrability of the complete input density, the complete flowed density,
and every selected-coordinate slice, it proves that the equation-(5.17)
complement flow preserves the integral over the complete one-based
`N`-particle carrier. It does not apply this identity inside the strict
retained projection fibers, establish their series-level operator collapse,
or interchange an integral with an infinite operator series.

The remaining Proposition-5.12 gap is therefore not “all complement-flow L1.”
The fixed-slice and complete-carrier theorems are proved at their explicit
integrability, summability, and compatibility boundaries. What remains is
their concrete use in the reindexed physical operator family, together with
actual equation-(5.17) provenance, physical subset-term
constancy/permutation invariance, strict retained-fiber collapse, the outer
subset and grand-canonical reindexings, integral/`tsum` or norm-majorant
justifications, the full equations-(5.36)--(5.39) assembly, and a theorem
closing Proposition 5.12.

### Physical-carrier correction completed after the initial handoff snapshot

An independent semantic audit rejected the temporary attempt to put
`linkCount = 0` inside `Definition53MoleculeReductionWitness`. Definition 3.8
topological reduction is link-agnostic, so Definition 5.3 is now correctly
link-agnostic as well; Footnote 7 remains the explicit
`noUnexpectedPrecollisions` field. The no-initial-link condition is imposed
only by the separate physical Section-5.1--5.2 carrier.

The following correction layer is now implemented and independently target-
built:

- `ExactPenrosePhysicalOneLayerCarriers.lean` defines physical one-layer,
  full, bounded, finite-enumeration, exact regular, exact error, and retained
  carriers. A physical Definition-5.3 event is the ordinary event conjoined
  with an independently supplied zero-link certificate.
- `ExactPenrosePhysicalEquation52.lean` retains the raw-presentation theorem
  only as a stronger conditional audit interface. The faithful theorem
  `lemma55_physical_equation52_classes` instead sums over bounded physical
  molecules modulo Definition-3.3 isomorphism, preserving root labels while
  forgetting non-root labels as required by Remark 3.4. Following Definition
  1.6(6), its event is descended by `Quotient.lift` from an explicit raw-event
  invariance hypothesis, not by existential saturation. That invariance, the
  finite class enumeration, and class-level unique reduction remain explicit
  hypotheses.
- `ExactClusterIsomorphism.lean` and
  `ExactPenrosePhysicalIsoTransport.lean` construct complete-component and
  deleted-cluster quotient equivalences, their owner square, line and cluster
  fibers, component counts, roots, and label-set transport.
- `DeletedClusterGraphIsomorphism.lean` and
  `ExactClusterRecollisionIsomorphism.lean` construct literal multigraph
  isomorphisms. They preserve edge identities, loops, parallel O-atoms, both
  endpoint slots, and parallel bonds; foresthood and circuit-rank
  recollision numbers follow from those exact graph isomorphisms.
- The literal exact Definition-5.7 regular and error predicates, including
  the unique saturated component, are invariant under the stricter physical
  isomorphism. Their physical dynamical subcarriers and quotient classes are
  now defined. Do not conflate these subcarriers with the literal
  Definition-5.7 predicates, which do not explicitly state zero initial
  links.
- `ExactPenrosePhysicalEquation526Carrier.lean` defines the strict physical
  printed pair and its componentwise all-label-preserving presentation
  quotient. It adds
  no interface or cross-link data and proves no split or bijection.
- `ExactPenrosePhysicalEquation525Carrier.lean` defines the physical bounded
  source, proposition-valued forest/schedule/creation realizability, the
  image-defined created representative, and its all-label-preserving quotient.
  Trace preservation proves that every created target has zero links. The raw
  and class forgetful maps are surjective.
- `ExactPenrosePhysicalEquation525SourceIsomorphism.lean` defines a strict
  source relation which transports the base, target, both possible-overlap
  slots, physical order, selected forest, schedules, edge ancestry, and final
  O-atom ownership. Identity, inverse, composition, a source setoid and class,
  and surjectivity to created classes are proved. The witness transports remain
  explicit boundary data; injectivity and bijectivity are not claimed.
- `ExactPenrosePhysicalEquation525ExtensionalSource.lean` supplies the
  paper-facing structural quotient of `(M, F, prec)`. It preserves base,
  target, both overlap endpoints, physical order, and the selected forest,
  while deliberately imposing no relation on hidden schedule/trace witness
  spaces. The old trace-transport quotient projects surjectively onto it; its
  forget map is surjective; and its raw uniqueness criterion is exactly
  quotient injectivity.  The boundary type is defined here; the later proved
  extensional-bijection module supplies its unconditional inhabitant.
- `ExactPenrosePhysicalEquation526SplitBoundary.lean` packages an explicit
  schedule, certified creation trace, whole-component restriction realization,
  and `2 <= Lambda`. It derives no-link certificates for both pieces and the
  exact physical regular/error classification, then constructs the strict
  physical pair and class. It asserts neither boundary existence nor
  choice independence.
- `ExactPenrosePhysicalEquation525BijectionBoundary.lean` proves that the raw
  uniqueness criterion is exactly equivalent to injectivity of the strict
  source-class forgetful map. An explicit proposition-valued boundary then
  yields the conditional class equivalence and both recovery laws. It has no
  inhabitant, proves no equality of raw representatives, and does not descend
  to the later Definition-3.3 quotient. This boundary belongs to the stronger
  trace-transport auxiliary quotient; the extensional module contains the
  paper-facing analogue.
- `ExactPenrosePhysicalEquation525Sums.lean` makes both representative-level
  summand invariance obligations explicit, descends the source and target
  terms with `Quotient.lift`, and proves the conditional strict-class
  summability and `tsum` reindexing. It supplies no boundary inhabitant and no
  non-root-label averaging theorem.
- `ExactPenrosePhysicalEquation525Reconstruction.lean` reuses the existing
  exact all-O trace reversal, recovers the literal selected-overlap finset
  from final O-atoms, and transports the selected-overlap subtype across
  target isomorphisms. It also factors raw uniqueness into base
  deletion-normal-form uniqueness and source coherence.  Later confluence and
  edge-naturality modules prove the paper-facing extensional reconstruction;
  this earlier file by itself remains only the factorization layer.
- `ExactPenrosePhysicalEquation526BijectionBoundary.lean` defines the exact
  created/pair split span. Surjectivity of both projections plus equality of
  fibers is equivalent to the split relation being the graph of a quotient
  equivalence. All graph, recovery, and uniqueness laws are conditional; the
  boundary has no inhabitant and adds no coordinate to the printed pair.
- `ExactPenrosePhysicalEquation526Sums.lean` descends invariant raw pair terms
  to the componentwise quotient and turns raw equality on every certified
  split into class-level compatibility. A supplied split-span boundary then
  transports signed summability and `tsum`; no physical term or non-root-label
  averaging result is constructed.
- `ExactPenrosePhysicalEquation525526Sums.lean` composes both conditional
  strict equivalences and both signed-series transports from source classes
  to printed pair classes. Both boundaries, all quotient invariance data, and
  both raw summand compatibilities remain visible hypotheses.
- `ExactPenrosePhysicalEquation517Series.lean` migrates the source-to-pair
  linear-operator series reindexing to the corrected strict physical
  quotients. It includes exact raw operator invariance, quotient descent,
  two-step compatibility, pointwise summability transport, and operator-series
  equality. It does not instantiate the paper's operator terms; the physical
  regular/error class split is supplied by the next module.
- `ExactPenrosePhysicalEquation526RegularError.lean` proves that regular/error
  membership descends to strict pair classes, is exhaustive and disjoint,
  and yields a multiplicity-free sum equivalence plus exact signed-series
  splitting. It is not the later Definition-3.3 class split.
- `ExactPenrosePhysicalEquation517RegularError.lean` lifts that split to
  pointwise-summable linear-operator families and conditionally identifies the
  source operator series with the regular plus error physical pair-class
  series. Concrete operator terms and complement-fiber collapse remain open.
- `ExactPenrosePhysicalEquation525ExtensionalSums.lean` and
  `ExactPenrosePhysicalEquation525526ExtensionalSums.lean` provide the scalar
  equation-(5.25) and composite source-to-pair reindexings on the paper-facing
  structural quotient. They require structural source invariance, not hidden
  trace-witness transport.
- `ExactPenrosePhysicalEquation517ExtensionalSeries.lean` and
  `ExactPenrosePhysicalEquation517ExtensionalRegularError.lean` provide the
  corresponding pointwise-summable operator-series reindexing and
  regular/error split. Both boundaries, concrete operator terms, and all
  compatibility data remain explicit.
- `Molecule/AllODeletionNormalForm.lean` proves the unconditional normal form
  visible at the C-skeleton level. Complete all-O deletions canonically
  transport C-atoms and maximal edge classes; terminal comparisons preserve
  side-resolved incidence, raw port arity, and, for full terminal molecules,
  exact raw edge form. The same results hold across exactly isomorphic source
  molecules. A terminating Newman-style theorem proves complete terminal
  molecule-data uniqueness from an explicit local terminal-diamond criterion,
  but does not inhabit that criterion.
- `ExactPenrosePhysicalEquation525DeletionNormalForm.lean` maps the generic
  line-coherent complete all-O normal-form criterion to the physical
  equation-(5.25) base-normal-form criterion. This module alone does not prove
  the line/port/layer/link lift or source coherence; the later global
  confluence and proved extensional-bijection modules complete that chain.
- `ExactPenrosePhysicalEquation526RestrictionChoiceIndependence.lean` proves
  that two whole-component restriction realizations over the same physical
  source, schedule, and certified trace are physically isomorphic through the
  common source carriers. The retained isomorphism is preserved by the common
  external-root rerooting, and the resulting strict physical equation-(5.26)
  pair classes are equal. This is genuine restriction-choice independence at
  fixed trace. The later canonical modules prove restriction existence and
  created coverage, and the still-later naturality module proves forward
  independence across schedules and traces. Broad pair coverage remains a
  separate stronger condition.
- `ExactPenrosePhysicalEquation525SourceCoherence.lean` proves that a physical
  base isomorphism canonically and uniquely determines the possible-overlap
  equivalence, preserves both endpoint slots, and preserves the printed
  four-coordinate physical order. For fixed base and target isomorphisms, the
  paper-facing structural source equivalence is exactly the single law that
  this canonical map carries the first selected forest to the second. Two
  supplied traces and a target isomorphism give a second selected-overlap map;
  pointwise agreement with the base-induced map implies that forest law.  The
  later proved extensional-bijection module establishes this agreement from
  bottom-edge ancestry and deletion edge-map naturality.
- `ExactPenrosePhysicalEquation525ExtensionalReconstruction.lean` packages the
  exact remaining reconstruction statement: target physical equivalence must
  admit a base physical isomorphism satisfying canonical forest compatibility.
  This existential criterion is equivalent to paper-facing raw uniqueness and
  quotient injectivity and is interchangeable with the existing bijection
  boundary.  Its inhabitant is supplied by the proved extensional-bijection
  module; uniqueness of an arbitrary chosen base isomorphism is not needed.
- `ExactPenrosePhysicalEquation525SourceCoherenceNaturality.lean` proves that
  the remaining selected-overlap compatibility is equivalent to a square
  indexed by final O-atoms and, in turn, to two ordered base-edge ancestry
  equations for every final O-atom. The first and second edge slots commute
  separately through both trace reconstructions and the base/target physical
  isomorphisms. This file isolates the exact reformulation; the later
  `ExactPenrosePhysicalEquation525ProvedExtensionalBijection.lean` proves the
  needed edge-map naturality and selected-forest law.
- `ExactPenrosePhysicalEquation525ProvedExtensionalBijection.lean` proves the
  lower-edge ancestry square for each retained or inserted O-atom, proves
  complete deletion edge-map naturality under the global normal-form
  isomorphism, transports the oriented possible-overlap endpoints, and carries
  the selected forest.  It consequently proves the reconstruction and forest-
  coherence criteria, injectivity of the extensional forgetful map, and the
  unconditional paper-facing equation-(5.25) extensional bijection boundary.
- `Molecule/ComponentRestrictionConstruction.lean` replaces the abstract
  whole-component target carriers by a canonical construction. It exactly
  renames the retained atom, edge, port, line, and internal-link subtypes;
  transports raw incidence, layers, link ends, bottom/top ends, and recursive
  traversals; and preserves empty ends, atom-free lines, loops, parallel edges,
  and diagonal link pairs. Given `CanonicalRestrictionWellFormed`, it produces
  a full `ComponentRestrictionRealization`. That condition is literally the
  standard `MoleculeData.WellFormed` predicate for the already-fixed target,
  not a hidden carrier choice; the next two modules inhabit it.
- `Molecule/ComponentRestrictionWellFormed.lean` proves all non-path fields of
  that target certificate without extra assumptions: both atom-valence laws,
  parent acyclicity, layer well-formedness, and initial-link well-formedness.
  It proves full canonical well-formedness equivalent to the exact
  `RawIncidence.LinePathWellFormed` proposition.
- `Molecule/ComponentRestrictionLinePathWellFormed.lean` inhabits that final
  proposition. It preserves exact full and side-resolved port fibers, bond
  orientation, all end arities, unique endpoints, the empty-line alternative,
  recursive traversal, both ordered-list `Nodup` laws, and equality with the
  full target edge fiber. Combined with the previous module, arbitrary finite
  families of complete components now have unconditional canonical
  `ComponentRestrictionRealization`s, including empty selections and atom-free
  lines.
- `RootedPenroseCanonicalComponentRestrictions.lean` canonically pulls the
  physical line labels back through the retained-line naming equivalence and
  packages the two canonical restrictions into the exact local equation-
  (5.26) realization. The low-level builder keeps the two ordinary target
  well-formedness certificates and the no-cross-link equality explicit. The
  final builders discharge well-formedness canonically and, on a no-link base,
  derive the link partition along the fixed trace. They make no claim about
  different schedules or traces by themselves; that comparison belongs to the
  later physical naturality module. They make no global bijection claim.
- `ExactPenrosePhysicalEquation526CanonicalRestriction.lean` combines those
  results on the physical source carrier. It retains the two-line-path-premise
  constructor as an audit interface, then proves a premise-free canonical
  split-boundary constructor for every supplied schedule and trace. It also
  proves the corresponding local physical split-relation witness, without
  schedule/trace existence or a global bijection. This constructor alone is
  not the later cross-trace naturality theorem.
- `ExactPenrosePhysicalEquation526CanonicalCoverage.lean` closes one exact
  clause of the global span: under `2 ≤ Lambda`, the created projection is
  surjective and the split relation is left-total. The proof selects a raw
  source presentation and its proposition-valued schedule/trace witnesses,
  then uses the canonical split boundary. The later naturality and forward-map
  modules close the unique-output direction across traces. Reverse
  faithfulness and broad pair coverage remain open.
- `ExactPenrosePhysicalEquation526PaperRootRealizedRange.lean` defines the
  exact range subtype of the paper-root forward map and proves its canonical
  equivalence with paper-root created classes.  It also restricts the proved
  equation-(5.25) equivalence to paper-root extensional source classes and
  composes the two equivalences into the exact source-to-realized-pair carrier
  correspondence.  This is an image theorem, not broad printed-pair coverage.
- `Proposition512Equation536PhysicalEquation517Source.lean` now indexes its
  source and created operator families by those paper-root subtypes.  The
  obsolete `Definition536Equation517PhysicalAmbientSourceCore.equation525`
  field is removed because the global extensional boundary is proved.  A
  private zero extension preserves the existing broad pair-family API; the
  resulting pair operator is the unique paper-root created operator on the
  exact range and is proved equal to zero off it.
- `ExactPenrosePhysicalEquation517PaperRootSupport.lean` defines realized
  regular/error pairs, realized retained images, and genuine realized
  complement fibers.  It proves the realized regular/error source split,
  equality with the legacy broad branch and complement series, and zero of
  unsupported broad regular complement series and retained actual-error
  operators.
- `ExactPenrosePhysicalEquation517PaperRootSupportedFactorization.lean`
  supplies minimal support-indexed regular factorization and error `O_1`
  boundaries, optional full-flow bridges carrying complement-flow summability
  plus supported equation (5.6), and a broad zero-extended regular aggregate.
- `Proposition512Equation536PhysicalActualErrorPaperRootSupport.lean` keeps
  normalized/no-link actual-error realized-image membership as an explicit
  source- and tail-count-dependent premise and proves the source operator is
  zero when that premise fails.

The old equation-(5.25)/(5.26) declarations remain conditional audit
interfaces where they retain raw carrier identities, hidden trace transport,
or broad equation-(5.26) coverage.  The paper-facing extensional equation-
(5.25) bijection is now proved unconditionally. Raw component recombination,
paper-root forward injectivity, and the exact paper-root realized-range
equivalence are also proved. Broad printed-pair coverage is false for the
current static carrier and is not required by the concrete equation-(5.17)
summation route.  The minimal support-indexed factorization and majorant
interfaces are now installed, without inhabitants or a full equation-(5.6)
construction.  The active frontier is to migrate the concrete equation-
(5.37)--(5.38) boundaries to these interfaces and supply their physical,
analytic, and orbit-level data.

## 6. Recommended correctness-review order

The highest-value review is semantic, not stylistic:

1. Audit the retained-component extraction boundary. Verify that it selects
   exactly the complete components containing an external root and does not
   identify the retained molecule with the full creation target.
2. Audit `RootedPenroseCreationTrace.lean`: check snoc ordering, the inserted
   `Fin.last` edge, endpoint orientation, and preservation of loops and
   parallel O-atoms. Treat trace existence as open unless it is constructed.
3. Check equations (5.21)--(5.29) together, with particular attention to the
   `AL(F)`/`AL'(F)` partition, the retained/discarded component split, parity,
   coordinate carriers, and right-to-left operator composition.
4. Audit the equation-(5.17) carrier chain and distinguish the exact
   conditional assembly from physical instantiation. Check the literal
   complement inside `Fin N`, finite versus infinite sum interchanges,
   regular/error composition order, termwise versus global `O_1`, cap locking,
   and the still-uninhabited localized equation-(5.6) boundaries.
5. Audit the equations-(5.35)--(5.39) chain against pages 48--49. In
   particular, keep the actual `O1` orbit distinct from the signed Penrose
   error class, verify that `n - (m - s)` is used before casting, and treat the
   post-L1 series as downstream of concrete tail reindexing and the
   series-level application of the proved fixed-slice complement-flow
   identity. The integrated equation-(5.39) boundary is an open premise, not
   a proved recurrence identity.
6. Review equation (5.10), including empty clusters, multiplicity-free joined
   edge pairs, and literal O-atom identities. Check that the full-reduction
   schedule is used only as a sufficient refinement of `1_prec`; its converse
   or redundancy remains open. Keep the geometric and dynamics realization
   boundary explicit.
7. Review the Definition-3.20/Definition-5.7 bridge and the implicit physical
   no-initial-link restriction in Sections 5.1--5.2. Confirm that syntactic
   Definition-5.7 predicates remain distinct from the corrected dynamical
   carriers, and audit exact `T^err` creation and all quotient relations.
8. Compare the two `RootedTruncatedPenroseData.selection` cases and every
   forbidden-set clause with page 47, including the Case-2 final edge and
   unique saturated component.
9. Review Lemma 5.5's exact unordered summation carrier, almost-everywhere and
   support hypotheses, first-event bridge, and equations (5.2)--(5.6).
10. Audit the exact Definition 3.20 families and Proposition 3.25 interfaces
   against every printed clause and epsilon exponent.
11. After each semantic change, regenerate the umbrella and declaration index,
   extend `scripts/AxiomAudit.lean`, update the paper crosswalk, and rerun the
   complete verification gate without resetting unrelated worktree changes.

Useful commands:

```sh
cd /Users/alan/Documents/lean/Boltzmann/boltzmann
lake build
python3 scripts/check_trust.py
python3 scripts/check_layers.py
python3 scripts/check_axioms.py
python3 scripts/generate_imports.py --check
python3 scripts/check_decls.py
bash scripts/verify.sh
```

The individual build and audit commands pass at this snapshot. The complete
verification command reaches its final clean-baseline check and then reports
the intended uncommitted differences in `Boltzmann.lean` and
`blueprint/lean_decls`; do not interpret that Git-state result as a failed
theorem or revert the generated integration to silence it.

## 7. Documentation map

- Project plan and fidelity contract: `../PLAN.md`
- Paper-to-Lean declaration crosswalk: `docs/PAPER_TO_LEAN.md`
- External inputs and assumptions: `docs/ASSUMPTIONS.md`
- Normalizations: `docs/NORMALIZATION.md`
- Source statement review ledger: `docs/STATEMENT_FREEZE.md`
- Molecule design scope: `docs/MOLECULE_SCOPE.md`
- Trajectory design scope: `docs/TRAJECTORY_SCOPE.md`
- Progress log: `docs/PROGRESS.md`
- Roadmap: `docs/ROADMAP.md`

No current status should be summarized as “the paper is formalized.” The
project has a substantial mechanically checked foundation, exact deleted
clusters and their auxiliary graph, conditional source-facing
cluster-expansion theorems, the rooted Penrose selection, exact graph transfer
for every supplied creation trace, boundary-relative equation (5.29), exact
equation-(5.25)--(5.26) index boundaries and local realization, the proved
paper-facing equation-(5.25) extensional equivalence, the exact paper-root
equivalence with the equation-(5.26) realized range, a conditional
physical pointwise/operator equation-(5.27) split, and a conditional regular
Definition-3.17 equation-(5.28) regrouping with physically aligned component
carriers. It also has exact equation-(5.17) series reindexing, literal
retained-complement carriers, an honest paper-root realized regular/error
split with zero unsupported retained families, minimal supported
factorization/`O1` boundaries and optional full-flow bridges, cap-locked
regular/error expansion boundaries, and a conditional retained-only
physical-shape assembly. The audited
Proposition-5.12 layer additionally has the real signed equation-(5.35)
series, exact equation-(5.37) factorial arithmetic, the genuine
already-reindexed post-L1 series used after equation (5.38), the
equation-(5.39) scalar prefactor bridge, classwise signed-Penrose domination,
a separately supplied
actual `O1` orbit with conditional upper domination, and conditional
equation-(5.33) assembly from the full integrated equation-(5.39) boundary.
None of those conditional boundaries closes Proposition 5.12. Creation-trace
existence for arbitrary selected forests, equation-(5.27) boundary
inhabitants, the initial and
error-family parts of (5.28), its retained general-molecule and component
C-molecule Definition-3.17 contexts and oracle data, extension-invariance
witnesses, retained strengthened-prescription proof, flow bridge, analytic
and carrier-bridge witnesses, the concrete created-operator/allowed-factor
realizations used by the equation-(5.25) source family, support-aware regular
factorization and error-domination inhabitants on the paper-root realized
range, the three equation-(5.37) support-only `L1` fields, the optional
full-flow bridges, the equation-(5.38) realized-support, majorant, physical
bridge, chart, tail-integrability, and nonroot integral-series inhabitants,
downstream consumption of the support-aware adapters, localized
equation-(5.6) inhabitants, the literal `1_prec`
converse, completion of the physical equation-(5.17) identity, the concrete subset/grand-canonical
reindexing, application of the proved fixed-slice complement-flow identity
inside the retained projection fibers, strict fiber collapse, Fubini and the
integrated equation-(5.39) identity, the cutting algorithm, the main analytic
estimates, and the final derivation of Theorem 1 remain future work.

## 8. Continuation after the handoff snapshot

The equation-(5.26) forward side has advanced materially beyond the snapshot
described above:

- Canonical complete-component restrictions are physically natural under an
  arbitrary all-label-preserving isomorphism of creation targets. This proves
  quotient-level forward choice independence across source presentations,
  forests, schedules, traces, and restriction witnesses.
- Under `2 <= Lambda`, created-side coverage and that naturality define a total
  forward map from strict created classes to strict printed-pair classes. The
  split relation is exactly its graph and has a unique output for every
  created class.
- Global all-O-deletion confluence now transports the literal lower-edge pair
  of every final O-atom naturally through the normal-form base isomorphism.
  This proves selected-forest coherence and the unconditional paper-facing
  equation-(5.25) extensional bijection boundary.
- On paper-root support, component recombination proves forward injectivity.
  Paper-root created classes are therefore canonically equivalent to the exact
  realized-range subtype, and paper-root extensional source classes are
  equivalent to that same range.  No broad pair-coverage conclusion follows.
- For the broad forward map, surjectivity is equivalent to broad pair coverage
  and injectivity is equivalent to broad reverse split faithfulness. Neither
  broad property is proved; injectivity is instead proved on the exact
  paper-root support. The broad error carrier omits the necessary Case-2 singleton-frontier
  condition, so broad pair coverage may be stronger than the paper's actual
  summation requirement.
- Unconditional fiberwise `tsum` transport is proved along the total forward
  map. Under injectivity, established split-term compatibility gives agreement
  on the realized image; an explicit off-range-zero proof then gives the full
  scalar and pointwise linear-operator series identities without broad pair
  coverage. Off-range vanishing is a genuine premise and must not be inferred
  for an arbitrary printed term.
- Created classes are equivalent to the subtype of the actual forward range
  under the explicit injectivity premise. This is the exact current meaning of
  “one-to-one with realized pairs.”
- The concrete equation-(5.17) source and created domains have been migrated
  to the paper-root subtypes.  Its zero-extended broad pair family is the
  unique paper-root created operator on the exact realized range and is
  proved equal to zero off range.  The global proved equation-(5.25) boundary
  replaces the former source-core boundary field, and no broad root-marker
  multiplicity remains in this concrete series.
- The exact range now splits into realized regular and error pairs with honest
  retained images and complement fibers.  The broad branch and complement
  series equal their realized-support forms, and unsupported regular
  complement series and retained actual-error operators are zero.
- Minimal supported regular factorization and error `O1` boundaries are
  installed. Optional full-flow bridges explicitly store complement-flow
  summability and supported equation (5.6), while the aggregate regular
  endpoint is zero-extended to the old broad retained carrier. Normalization
  plus no links does not imply source/`k` realized actual-error support.
- The equation-(5.37) support-aware stack now reindexes the fixed-tail regular
  source to the exact realized four-level carrier, isolates its three-field
  `L1` boundary, and collapses each realized complement fiber to the
  `supportedFactorizedOperator` after integration.  It asks nothing analytic
  off support and proves no full-flow, covariance, orbit, or factorial
  conclusion.
- The equation-(5.38) support-aware stack now supplies the thirteen-name
  supported/zero-extended majorant core, an explicit support/full-flow sector
  adapter, a representative theorem that reapplies rather than transports
  support, and legacy plus preferred Tonelli post-`L1` assemblies.  The
  preferred assembly removes global support injectivity, but both assemblies
  retain explicit support, majorant, full-flow, physical-bridge, chart,
  integrability, and integral-series fields.
- The strict created quotient maps surjectively to the coarser Definition-3.3
  quotient on the same representatives. Strict regular/error pair branches
  have canonical one-way projections to `Definition511F` and
  `Definition511FError`. No reverse map or injectivity is claimed.
- The finite subgroup of line permutations fixing every root line pointwise
  is formalized and proved equivalent to permutations of the non-root-line
  subtype, hence has cardinality `nonrootLineNumber.factorial`. Its induced
  relabeling preserves Definition-3.3 equivalence. It is not identified with
  a quotient fiber.
- The fixed-carrier Remark-5.13 orbit sum and normalized real average are now
  defined. Their denominator is proved to equal both the root-stabilizer
  cardinality and `(particleLineNumber - s).factorial` under the printed
  root-label condition. Reindexing by another fixed-carrier non-root
  permutation preserves the sum and average. Every exact regular/error
  representative now has an increasing normalized representative in the same
  Definition-5.11 class, and root-fixing permutations are proved equivalent
  to the entire fixed-carrier family with unchanged full and root label sets.
- Under the explicit sufficient hypothesis `Remark513PhysicalInvariant` on an
  abstract raw term, normalized-orbit transport proves representative
  independence and defines `definition511FRemark513Average` and its error
  analogue by `Quotient.lift`. These class functions have exact
  `(particleLineNumber - s)!` formulas and now lift pointwise to arbitrary
  external parameter types.
- Positivity of the paper's physical labels is explicit in the canonical
  normalization bridge. Under that premise, increasing normalization is an
  order-preserving Definition-5.7(2c) relabeling, and carrier-exact equation
  (5.15) gives pointwise equality of the Penrose operator before and after
  normalization. The premise prevents a natural-number label `0` from
  reversing cross root/non-root order.
- The two equation-(5.32) expressions are defined on exact root/non-root line
  carriers. They use the exact preceding-layer time, integer epsilon power,
  signed Penrose operator, concrete unsigned associated operator, and explicit
  integrability. Signed integrability and the complete signed term transport
  to the normalized representative. Positive normalized labels now give the
  exact physical chart `j - 1`, and `PaperConfiguration d s` is converted to
  the exact root carrier. Separately, the canonical internal line chart is
  covariant under physical molecule isomorphisms, conditional on density
  renaming and carrier-exact equation (5.15); integrability, the non-root
  integral, and the epsilon prefactor all transport exactly. Ordinary finite-
  coordinate permutation symmetry implies the required density-renaming law.
  With explicit regular/error integrability families, these canonical-chart
  raw terms descend to `Definition511F` and `Definition511FError` and retain
  exact normalized-permutation formulas with the printed factorial divisor.
- The abstract equation-(5.34) outer sum is now a dependent Sigma `tsum` over
  each Definition-5.11 class and the non-root permutations of a chosen
  normalized representative. The nested class/fiber sum flattens under an
  explicit `Summable` premise. The theorem is specialized to the concrete
  regular and error canonical-coordinate class functions and to their literal
  physical-coordinate signed counterparts. Compatibility of normalized
  physical `j - 1` charts is characterized exactly by
  `lineFinEquiv = finCongr lineCount_eq.symm`; it is not automatic from
  physical-label preservation. Under an explicit compatibility family and
  normalized-only integrability family, zero extension gives physical
  Definition-5.11 descent with the exact factorial formulas. A supplied
  `Finite` instance for either quotient carrier implies outer summability, but
  no finiteness or analytic summability theorem is asserted. These physical
  error results remain signed analogues and are kept separate from the
  paper's upper/absolute error-bound term.
- The upper equation-(5.32) term is now formalized independently with the
  unsigned associated operator applied to the absolute density, the exact
  epsilon power and preceding-layer time, literal paper root coordinates, and
  explicit integrability. Under an explicit family of realizations together
  with stored-chart compatibility, unsigned-operator covariance, and density
  invariance for every Definition-3.3 isomorphism, the upper raw term on exact
  error representatives is invariant and descends directly to
  `Definition511FError`. Its representative theorem has no normalization or
  factorial factor, exactly reflecting that invariance.
- The Remark-5.13 normalized average of the upper raw term is proved equal to
  the direct quotient lift. The outer upper error-class sum is defined on an
  explicit pointwise `Summable` domain, is nonnegative for `0 < epsilon`, and
  has the equation-(5.34) dependent factorial-orbit expansion as a consistency
  identity. A supplied finite error quotient is sufficient for summability.
  This upper-term layer by itself claims no recurrence decomposition,
  equation-(5.33) inequality, analytic summability, or inhabitant of the
  realization/naturality/integrability families. The later conditional
  assembly uses all of those missing inhabitants as explicit hypotheses.
- The audited Proposition-5.12 scalar layer now proves the conditional real
  equation-(5.35) series, equation-(5.37) factorial coefficient, post-L1
  tail-series algebra used after equation (5.38), and equation-(5.39) epsilon
  prefactor. A supplied actual `O1` orbit has conditional summability and
  upper domination, and the full integrated equation-(5.39) boundary implies
  both displayed claims in equation (5.33). The later carrier layer proves
  both the fixed-slice and complete-configuration complement-flow integral
  identities, but their use inside strict retained fibers, physical term
  constancy, outer reindexing, integral/series interchange, actual
  equation-(5.17) provenance, and all concrete inhabitants remain open, so
  Proposition 5.12 is not closed.
- Canonically unrooting a printed retained coordinate is proved to be a
  section of rerooting by `[1,s]`. It is not identified with an arbitrary
  historical pre-split restriction. The separate reroot-stability theorem
  gives the exact condition for such recovery.
- A full finite-carrier disjoint union now constructs well-formed labeled
  molecules with exact incidence, layers, initial links, traversals, and
  disjoint labels. Applied to a physical equation-(5.26) pair after canonical
  unrooting, it gives a one-layer no-link glued candidate with label set
  `[1,N]` and exactly `N` particle lines. The candidate is not yet certified by
  a selected forest and O-creation trace. Componentwise physical pair
  equivalence does produce a physical isomorphism of glued candidates, so the
  candidate construction is well-defined on the strict pair quotient.
- The complete components of a disjoint union are now classified exactly as
  the disjoint, exhaustive images of the two source component carriers. The
  canonical restriction to either image recovers the source molecule data,
  and the hard-sphere wrapper upgrades both recoveries to physical labeled-
  molecule isomorphisms.
- For the glued candidate, components owning a label in `[1,s]` are exactly
  the left image. Hence any certified creation trace with that literal target
  has precisely the expected retained/discarded partition. Under the explicit
  creation certificate and `2 <= Lambda`, an explicit canonical split recovers
  the requested pair class and proves that it belongs to the realized forward
  range. Certified all-O deletions can now be reversed into literal labeled
  O-creation chains, and the new certificate packages the base, selected
  forest, schedule, label law, and per-step ancestry into the required trace.
  Existence of those fields and broad surjectivity are not claimed.

The immediate Proposition-5.12 frontier is still the concrete equations-
(5.36)--(5.39) bridge.  The new equation-(5.37) stack supplies an exact
realized fixed-tail carrier, support-only `L1` interface, and integrated
supported-factorization endpoint, while the new equation-(5.38) stack adapts
explicit support, majorant, and full-flow inputs to the existing post-`L1`
boundaries.  It remains necessary to construct those inputs and connect the
result to `Definition512Equation539IntegratedBoundary` through physical term
identification, covariance and permutation invariance, orbit and factorial
steps, subset and grand-canonical reindexing, the remaining integral/series
interchanges, and the required analytic, naturality, domination, and
summability inhabitants.  The adapters do not themselves close that consumer
chain.

Raw retained/discarded recombination and paper-root forward-map injectivity
are now proved, as are the paper-facing equation-(5.25) extensional boundary
and the exact paper-root source/created-to-realized-range equivalences.  The
concrete equation-(5.17) pair operator is singleton on that range and zero off
it.  Honest realized regular/error carriers, support-series equalities,
minimal factorization/majorant boundaries, and the broad zero-extended regular
aggregate are also installed.  The support-aware equation-(5.37) carrier,
`L1`, and integrated factorization adapters and the equation-(5.38) majorant,
orbit-support, and post-`L1` compatibility adapters are now installed as well.
Their physical and analytic inhabitants, optional full-flow bridges, and
final downstream consumption remain open, as do physical-chart compatibility
and concrete orbit summability. Broad
pair-carrier reconstruction or surjectivity is neither proved nor needed and
must not replace the precise realized-range obligations.

## 9. Current audit delta after the handoff snapshot

The repository has advanced beyond the metrics and equation-(5.38) frontier
recorded in Sections 3 and 8.  The current verified checkpoint has a
9,140-job umbrella build, 484 umbrella imports, 485 Lean files in the trust
scan, 484 project modules and 915 internal import edges, 6,009 declarations
in the blueprint index, and 3,856 declarations in the axiom audit.  The
permitted axiom set is still exactly `Classical.choice`, `Quot.sound`, and
`propext`; the umbrella also compiles with `--trust=0`.

The following new modules deserve priority review:

- Frozen candidate
  `Proposition512Equation537PhysicalPaperRootRealizedPlacementOrbit.lean`
  exactly reindexes a realized placement fiber by the restricted subtype of
  fixed-carrier permutations that stay realized.  It upgrades this to the
  complete `q!` orbit, for `q = |M|_p - s`, only from explicit
  all-permutations-stay-realized and
  supported-faithfulness fields, and retains the complete nonconstant
  permutation numerator in the normalized average.  It supplies no public
  realized-coverage theorem.
- Frozen candidate
  `Proposition512Equation537PhysicalPaperRootRealizedSubsetFactorial.lean`
  reduces cross-subset covariance to one equality of complete realized-
  placement aggregates.  That field gives the exact `1 / n!` times
  `choose n q` collapse and the support-only factorized specialization.  No
  `TermConstant`, termwise covariance, or support transport is hidden in the
  boundary.
- Frozen candidate
  `Proposition512Equation538PhysicalActualErrorPaperRootZeroExtendedNormalizedTail.lean`
  has exactly three analytic fields: discarded-tail integrability, strong
  measurability of the actual normalized terms, and a zero-extended-majorant
  `L1` boundary.  It derives actual product-norm summability, the actual
  `Definition538IntegralTsumBoundary`, and integral--`tsum` interchange
  without a realized-support or full-flow field.
- Frozen candidate
  `Proposition512Equation538PhysicalActualErrorPaperRootZeroExtendedPostL1Adapter.lean`
  keeps the legacy and Tonelli endpoints separate.  Given explicit realized
  support and `FullFlow`, each thin adapter derives both `tail_integrable` and
  `nonroot_integral_tsum`, removing the former extra tail-integrability
  argument.  The matching physical bridge, realizations, and chart remain
  explicit.  It does not construct support, `FullFlow`, equation (5.6),
  positivity, coverage, or final consumer closure.
- `Proposition512Equation537PhysicalPaperRootRealizedSourceTailReindexing.lean`
  defines the support-only Definition-5.11/subset/placement/complement carrier
  and its exact equivalence with realized regular pairs.  The old broad-typed
  fixed-tail source value equals this realized series, but the module performs
  no analytic or symmetry step.
- `Proposition512Equation537PhysicalPaperRootRealizedIntegralReindexing.lean`
  replaces the broad analytic interface by exactly three realized-carrier
  fields: countability, term integrability, and integrated-norm summability.
  It proves fixed-tail integral--series interchange without any off-support
  analytic obligation.
- `Proposition512Equation537PhysicalPaperRootSupportedRegularSourceFactorization.lean`
  collapses the realized-complement integral series to the minimal
  `supportedFactorizedOperator`.  Its integrated endpoint is not a full
  complementary-flow statement and uses no equation-(5.6), covariance,
  orbit, or factorial premise.
- `Proposition512Equation536PhysicalActualErrorPaperRootMajorant.lean`
  contains the thirteen-name core: explicit realized support, minimal
  supported majorants and tail bounds, honest zero extension, and the
  separate full-flow sector adapter.  Only the adapter consumes explicit
  complement-flow summability and equation (5.6); neither is derived from
  support.
- `Proposition512Equation538PhysicalActualErrorPaperRootOrbitSupport.lean`
  reapplies the support family at the concrete permuted representative and
  tail count.  It proves no covariance or orbit coverage of realized support.
- `Proposition512Equation538PhysicalActualErrorPaperRootPostL1Assembly.lean`
  is the legacy support-aware assembly.  It retains the support-injective
  physical bridge and keeps support, majorant, full-flow, chart,
  tail-integrability, and nonroot integral-series data explicit.
- `Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssembly.lean`
  is the preferred multi-preimage assembly.  It removes global support
  injectivity through the Tonelli retained-lift bridge but keeps the same
  remaining explicit inputs and does not infer support, positivity, coverage,
  or final consumer closure.
- `Proposition512Equation537Definition511TailResidualEquation532Upper.lean`
  pulls the direct unsigned upper error term to honest residual-placement
  fibers.  Its permutation-family factorial identity is unconditional, while
  equality with the actual residual `tsum` explicitly requires `Faithful`.
- `Proposition512Equation537PhysicalTailPermutation.lean` and
  `Proposition512Equation537PhysicalRetainedNormalizationPermutation.lean`
  construct the root-fixed normalization of actual quotient-descended tail
  subsets and retained physical labels.  They prove exact set mapping and
  full-configuration volume preservation, but no molecule, density, or
  Penrose covariance.
- `ExactPenrosePhysicalEquation525AllowedFactorNaturality.lean` separates
  equation-(5.25) `AL(F)` naturality into allowed-set membership and
  individual Definition-5.3 factor laws.  The finite-product and complete
  source-operator naturality theorems are derived from those local premises;
  the premises themselves are not constructed from geometry.
- `Proposition512Equation538PhysicalMarginalTailBridge.lean` is the corrected
  equation-(5.38) carrier.  Every residual-placement contribution contains
  the concrete retained Penrose operator applied to the normalized
  pushforward of the quotient marginal.  The earlier marginal-only scalar
  formulation was rejected.  The surviving `termwise` premise now exposes
  the exact missing covariance and factorial collapse, and no Penrose operator
  is commuted with an infinite `tsum`.
- `Proposition512Equation539PhysicalIntegratedBridge.lean` proves the regular
  fixed-class, fixed-representative integration bridge.  Fixed-`k` operator
  placement, pointwise signed-tail input identification, and whole-series
  Penrose--`tsum` compatibility are three separate hypotheses.  Explicit
  term integrability and an integrated-norm majorant justify the nonroot
  integral--series interchange and yield the root-scaled signed
  equation-(5.32) term.
- `Proposition512Equation538PhysicalRetainedNormalizationCoordinates.lean`
  restricts the root-fixed ambient permutation to retained and discarded
  label carriers, lifts both restrictions to measure-preserving configuration
  equivalences, and proves exact split/merge commutation.  It contains no
  physical covariance claim.
- `Proposition512Equation538PhysicalTailFactorialCollapse.lean` proves the
  exact `1/k!` coefficient for the concrete coupled regular and signed-error
  terms under explicit per-subset anchors, `Faithful`, placement constancy,
  anchor identification, and subset constancy.  Those inhabitants remain
  unproved and must not be treated as automatic consequences of Remark 5.13.
- `Proposition512Equation538PhysicalTailOrbitFactorialCollapse.lean` is the
  paper-faithful main route.  It assumes no individual placement-term
  constancy.  Under explicit anchors and `Faithful`, each residual `tsum`
  becomes its full permutation numerator; covariance is required only for
  those complete numerators across tail subsets.  The conclusion retains
  `1/(|M|_p-s)! * orbitNumerator` and therefore matches equations
  (5.34), (5.37), and (5.38).  The term-constant module above is only a
  stronger sufficient special case.
- `Proposition512Equation538PhysicalMarginalNormalizationCoordinates.lean`
  gives the direct source-to-normalized discarded and retained configuration
  equivalences for the actual marginal split.  It proves the inverse full-map
  merge formula and exact volume/integral transport, but no integrand
  covariance.
- `Proposition512Equation538PhysicalTailOrbitCovarianceBoundary.lean` replaces
  the earlier opaque aggregate covariance premise by explicit per-subset
  anchor carriers, `Faithful`, permutation transports to the chosen normalized
  representative, and termwise covariance along `permutationToFiber`.  It
  derives the complete orbit numerator and factorial average without any
  placement-term constancy.  The physical inhabitants remain unconstructed.
- `Proposition512Equation539PostL1Orbit.lean` constructs each normalized
  post-L1 orbit integral once per dependent class/permutation index and proves
  it equals the matching physical equation-(5.32) orbit term.  Its outer
  theorem uses equation (5.34) in the correct direction; no class aggregate is
  repeated once per permutation.  The `SignedError` branch remains separate
  from both upper and actual recurrence errors.
- `Proposition512Equation539PhysicalOrbitAssembly.lean` packages the remaining
  global equation-(5.39) identity on the regular post-L1 orbit plus the supplied
  actual `O1` orbit.  Both series carry genuine summability fields.  The module
  proves conversion to `Definition512Equation539IntegratedBoundary` and the
  regular Definition-5.11 class-sum form, while leaving the actual orbit
  syntactically unchanged.  The global identity itself is still a field, not a
  proved theorem from the physical expansion.
- `Proposition512Equation539PhysicalErrorIntegratedBridge.lean` and the two
  physical raw-term bridge modules provide the signed-error fixed-class
  analogue and identify normalized regular/error representatives with their
  literal physical raw equation-(5.32) terms.  The error result is signed and
  is neither the upper error nor the actual recurrence error.

The most important semantic boundary is unchanged: none of these results
constructs `Definition512Equation539IntegratedBoundary`.  The exact finite
factorial algebra is now available conditionally, but its physical full-orbit
covariance and placement-faithfulness inhabitants remain open, as do the outer
tail-to-post-L1 identification, actual equation-(5.17) error-orbit provenance,
and construction of the global grand-canonical/integral--series equality.
The signed exact-error post-L1 branch must not be identified with either the
direct unsigned upper error term or the actual recurrence error.

## 10. Paper-root class-first and actual-error consumer checkpoint

Two frozen production modules now sharpen the equation-(5.38)--(5.39)
frontier.  Their integrated verification metrics are recorded in Section 9.

- `Proposition512Equation538PhysicalPaperRootRealizedRegularClassFirst.lean`
  is frozen at SHA-256
  `de76bec724a2c028c509c4337ea3d39a6278398eb86aec252f93a96d38f2c1e0`
  and exposes exactly 18 public declarations and projections.  For a
  Definition-5.11 class it sets `q = |M|_p - s`; support at complementary
  count `k` is exactly `Nonempty` of the dependent sigma of an admissible
  subset at `q + k` and a realized placement over that subset.  The local
  orbit boundary is requested only from a proof of this support, and the
  shifted term is definitionally zero off support.  On support it keeps the
  complete generally nonconstant Remark-5.13 permutation numerator and the
  exact `(1/q!)(1/k!)` coefficient.  The boundary's sole new analytic field
  is product-norm summability of the zero-extended shifted `(class, k)`
  family; ambient product summability and the required Fubini rearrangement
  are derived.  Its final endpoint reindexes only the regular fixed-source
  series.
- `Proposition512Equation539PhysicalActualErrorPaperRootConsumer.lean`
  is frozen at SHA-256
  `8d05988d811e81dba3031806307ce12a30490a093c459468cadb7556d5f1aadc`
  and exposes exactly 8 public declarations and projections.  Starting from
  the preferred paper-root Tonelli post-`L1` assembly, it constructs the actual
  Remark-5.13 orbit and derives upper-orbit domination, actual-orbit
  summability, the existing physical-orbit and integrated boundaries, and
  the conditional equation-(5.33) conclusion.  Its consumer boundary has
  exactly three fields: regular post-`L1` orbit summability, unsigned upper
  orbit summability, and the explicit global equation-(5.39) identity.

The remaining frontier is not hidden by either module.  No realized-support
or full-orbit coverage inhabitant, `FullFlow`, equation-(5.6) bridge,
positivity theorem, or proof of the global equation-(5.39) identity from the
physical source expansion has been constructed.  Consequently the full
regular-plus-actual equation (5.38), unconditional equation (5.33), and final
Proposition 5.12 are still open.  In particular, the global identity is a
field of the three-field consumer, not a theorem supplied by its Tonelli
assembly.

## 11. Paper-root equation-(5.39) source and closure checkpoint

Three later frozen modules sharpen the preceding frontier.  Their integrated
verification metrics are recorded in Section 9.

- `Proposition512Equation539PhysicalPaperRootSourceSplit.lean` is frozen at
  SHA-256
  `39d29e0139f64b3db9693b58dad38f442c6fa850709d6a32de43b3c8e5b4f7b2`
  and exposes exactly 4 public declarations.  It introduces only the
  unchanged actual ambient source summand, not a new boundary.  Actual-tail
  integrability is derived by subtracting the support-aware regular tail from
  the integrable total full-flow source slice.  Actual ambient-series
  summability is derived by subtracting the regular ambient series from the
  complete source series.  Its final endpoint writes the target exactly as
  the regular class-first series plus the unchanged actual ambient series,
  under the unique exterior root epsilon factor.
- `Proposition512Equation539PhysicalPaperRootRealizedRegularSupportBridge.lean`
  is frozen at SHA-256
  `ded381fa64bd37b9c5a3a42a80233952c28ca8d863c3907b8b6052776cd3f83d`
  and exposes exactly 14 public declarations and projections.  Its physical
  orbit equivalence and permutationwise full-tail/nonroot equality are
  required only on genuine realized support; off support, the target
  `k`-term is explicitly zero.  The boundary separately retains
  Penrose--`tsum` compatibility, every permutation's integral--`tsum`
  boundary, and flattened target-orbit summability.  It preserves the
  generally nonconstant complete permutation orbit and the exact `1/q!`,
  single root rescaling, and `1/k!` factors, and proves both the class-first
  and original regular source series equal the flattened post-`L1` orbit.
  It supplies no broad-placement adapter, universal coverage, or orbit
  constancy.
- `Proposition512Equation539PhysicalPaperRootGlobalIdentityClosure.lean` is
  frozen at SHA-256
  `6848d06c636e39e10050f34a492e51ac1218fa1624991de36d083f477a20ecc0`
  and exposes exactly 6 public declarations and projections.  Its boundary
  stores only four residual facts: regular post-`L1` orbit summability,
  unsigned upper-orbit summability, the regular shifted-source equality, and
  the actual ambient-source equality.  It derives the existing consumer's
  global equation-(5.39) identity from the source split rather than retaining
  that identity as another field.  The actual ambient-to-actual orbit
  equality remains explicit.

The honest local frontier is now narrower but still open.  Universal
class-tail support would require a realized admissible placement witness;
the supported regular bridge additionally needs realized-orbit equivalence
and permutationwise physical equality.  The actual post-`L1` route still
depends on its explicit paper-root support and `FullFlow` assembly, while
`FullFlow` still carries complementary-flow summability and the supported
equation-(5.6) identity.  The actual ambient-to-actual orbit equality is not
derived by these modules.  None of these facts may be replaced by broad
placement coverage, cancellation-based support inference, or constancy of
the Remark-5.13 orbit.

## 12. Paper-root support/full-flow and actual class-first checkpoint

Two frozen modules make the next frontier exact without claiming its missing
physical inhabitants. Their verification is included in the Section-9
metrics.

- `ExactPenrosePhysicalEquation517PaperRootSupportFullFlowFrontier.lean` is
  frozen at SHA-256
  `c2bb10fa9c6ed155ea9c2104c81b1a8f711cb3d9928ab08b7f02951dc52187c9`
  with exactly five public declarations:
  `definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport_iff_exists_equation525Source_retained_eq`,
  `Definition510Equation517PhysicalPaperRootRealizedErrorComplementCoversBroad`,
  `definition510Equation517PhysicalPaperRootRealizedErrorComplementCoversBroad_iff_all_mem_forwardRange`,
  `definition510Equation517PhysicalPaperRootErrorMajorant_of_broadEquation56_and_localCoverage`,
  and
  `definition510Equation517PhysicalPaperRootErrorFullFlowBridge_of_broadEquation56_and_localCoverage`.
  The first theorem gives the exact source-image criterion for realized
  support, including literal retained-coordinate equality. The next two
  identify fixed-retained complement coverage with membership of every broad
  complement pair in the paper-root forward range. The final constructors
  pull a supplied broad equation-(5.6) boundary back through this local
  coverage to obtain the paper-root majorant and `FullFlow` bridge. The
  module proves no coverage, global surjectivity, broad equation-(5.6)
  inhabitant, or unconditional `FullFlow`.
- `Proposition512Equation538PhysicalPaperRootActualErrorClassFirst.lean` is
  frozen at SHA-256
  `557a19b8b0a91187489ba1f9104a61fa06435a0db341d36fd3d3ba195b093772`
  with exactly twelve public declarations and projections:
  `Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary`,
  its `subset_eq_normalized` field,
  `Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary`,
  its `index_countable`, `term_integrable`, and
  `integral_norm_summable` fields,
  `Definition538PhysicalPaperRootActualErrorClassFirstBoundary`,
  its `integration`, `covariance`, and
  `shifted_product_norm_summable` fields, and its
  `fixedSourceSeries_summable` and `eq_classFirstShifted` theorems. The
  fixed-tail boundary is actual-only and has three fields. Subset covariance
  has one field, is required only under physical support, and extends across
  unsupported classes because their genuine placement fibers are empty. The
  class-first boundary has three fields and its shifted product norm is the
  sole global analytic input. It derives actual fixed-source summability and
  the literal shift `n = (|M|_p - s) + k`.

The second module intentionally has no regular branch, broad covariance
premise, realized-support family, `FullFlow`, equation-(5.6) input, post-`L1`
orbit, or unsigned-upper term. The first module shows exactly how local
coverage and a broad equation-(5.6) boundary would supply the paper-root
full-flow data, but constructs neither premise. These boundaries must remain
visible while the actual ambient-to-orbit equality is pursued.

## 13. Actual source-orbit bridge and strict closure checkpoint

Two frozen production modules close the theorem-facing equation-(5.39)
composition without constructing the remaining physical inhabitants.

- `Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitBridge.lean`
  is frozen at SHA-256
  `c8b95b77580f95146a2ecd5780931daa119612dfe0a3a20f079b5c40d2ac589d`
  with exactly sixteen public declarations and projections. Its inventory is
  `Definition539PhysicalPaperRootActualRetainedTailSupport`,
  `Definition539PhysicalPaperRootActualLocalOrbitBoundary` and its
  `representative`, `faithful`, `permutationTransport`, and
  `weightedSourceIntegral_eq_paperRootActualNonrootIntegral` fields,
  `definition539PhysicalPaperRootActualTargetKTerm`,
  `Definition539PhysicalPaperRootActualAmbientBridgeBoundary` and its
  `classFirst`, `localOrbit`,
  `targetK_eq_zero_of_not_sourceSupport`, and
  `flattenedTargetOrbit_summable` fields, and the four endpoints
  `rootRescaling_mul_shiftedSourceTerm_eq_targetKTerm`,
  `classwiseShiftedSourceSeries_eq_paperRootActualOrbitFiber`,
  `classFirstShifted_eq_flattenedPaperRootActualOrbit`, and
  `actualAmbientSource_eq_flattenedPaperRootActualOrbit` in the boundary
  namespace.
- Carrier support is source-independent nonemptiness of an admissible subset
  at `(|M|_p - s) + k` together with a genuine actual-error placement. The
  local four-field boundary is requested only under this support. It retains
  the generally nonconstant complete nonroot-permutation orbit, the literal
  `1 / (|M|_p - s)!`, the unique exterior
  `epsilon^(s(d-1))`, and `1 / k!`. The bridge imports the committed actual
  class-first result rather than duplicating fixed-tail integration or the
  ambient-to-class-first reindexing.
- `targetK_eq_zero_of_not_sourceSupport` is exactly an aggregate premise: the
  complete finite-permutation target `k`-sum is zero off retained-placement
  support. It is not permutationwise vanishing, does not rule out
  cancellation, and supplies no coverage theorem. Likewise,
  `flattenedTargetOrbit_summable` remains a visible modular premise. The later
  strict closure also derives upper-orbit summability from the direct upper
  class series and the consumer controls the actual orbit by domination, so
  retaining this bridge-local field is explicit API redundancy and current
  debt, not a hidden implication.
- `Proposition512Equation539PhysicalPaperRootStrictClosure.lean` is frozen at
  SHA-256
  `67afddcc17cdc7f3b452ed9d109a1c3ffcbc6cb68613d4f4d18642fa0d8062b4`
  with exactly two public theorems:
  `definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges` and
  `definition512Equation533_of_strictPaperRootSourceBridges`. The first fills
  the committed four-fact closure from the strict regular and actual bridges.
  Its direct `Definition511FErrorEquation532UpperSummable` input, together
  with upper naturality, density invariance, and upper integrability, derives
  complete unsigned upper-orbit summability through equation (5.34); it does
  not ask again for a raw upper-orbit summability field. The second adds
  equation (5.15) and regular charted integrability and then invokes the
  existing conditional equation-(5.33) consumer.

Both strict-closure public theorems use only `propext`, `Classical.choice`, and
`Quot.sound`. Strict direct compilation with warnings as errors and trust zero
passes, and the frozen module target builds `9007/9007` jobs. The integrated
checkpoint passes a 9,142-job build, 486 umbrella imports, a 487-file trust
audit, a 486-module/923-edge layer audit, 3,874 axiom-audited declarations,
and 6,027 blueprint declarations.

The remaining final premises are still visible. The regular bridge requires
its realized class-first boundary, complete supported orbit, permutationwise
physical equality, and analytic flattening inputs. The actual bridge requires
its actual class-first boundary, the four-field local orbit data, aggregate
off-support zero, and flattened actual-orbit summability; its supplied Tonelli
assembly still contains realized support, paper-root majorants, `FullFlow`,
the physical retained-lift bridge, chart identification, tail integrability,
and nonroot integral--series interchange. The strict conditional endpoint
also keeps equation (5.15), density invariance, both integrability families,
upper naturality, and direct upper-class summability explicit. No module here
constructs coverage, `FullFlow`, the supported equation-(5.6) identity,
positivity, or an unconditional Proposition 5.12 theorem.

## 14. Residual summability and source-orbit provenance checkpoint

Three production changes narrow the current internal frontier without
changing the paper carriers.

- `Remark513Equation532UpperClassSummabilityCriterion.lean` is frozen at
  SHA-256
  `6d88438b161c6fcc1637fed430c07ba1dde6c8d0818f3365930c30a955d2e046`,
  172 lines, and exactly four public theorems:
  `definition511FErrorEquation532UpperSummable_of_summableMajorant`,
  `definition511FErrorEquation532UpperSummable_iff_exists_majorant`,
  `definition511FErrorEquation532UpperSummable_all_iff_forall_exists_majorant`,
  and
  `definition511FErrorEquation532UpperSummable_all_of_commonMajorant`.
  For positive `epsilon`, fixed-source upper-class summability is equivalent
  to the existence of a summable class majorant. Uniform pointwise
  summability has the exact order `forall z, exists majorant_z`; a single
  common envelope is a stronger sufficient condition. No envelope inhabitant
  is constructed. The analytic boundary's grand-canonical
  `error_series_summable` is a distinct particle-count `n`-series and cannot
  fill this Definition-5.11 class obligation.
- `Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitProvenance.lean`
  is frozen at SHA-256
  `c504f3262a901afd8e65a98c885297906a707e7cc579efbae32f866bd1c63807`,
  426 lines, and exactly four public declarations:
  `definition539PhysicalPaperRootActualRetainedTailSupport_of_classSupport`,
  `definition539PhysicalPaperRootActualTargetKTerm_eq_zero_of_not_retainedTailSupport`,
  `definition539PhysicalPaperRootActualLocalOrbitBoundary_of_sourceTailMarginalBridge`,
  and
  `definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_sourceTailMarginalBridges`.
  A physically supported class supplies a broad retained-tail placement at
  every shifted count through its chosen normalized representative and the
  exact tail-fiber equivalence. Empty carrier support therefore forces the
  complete zero-extended target aggregate to vanish. The conclusion is not
  permutationwise. The older source-to-tail-marginal bridge is reanchored to
  the current four-field local orbit boundary, and the reduced ambient
  constructor derives its off-support field internally.
- `Proposition512Equation539PhysicalPaperRootRealizedRegularSupportBridge.lean`
  is now frozen at SHA-256
  `39ccd164535ffaf635022ff618051d5eb8b68846d961e4f90cb90d9694dc5de8`,
  684 lines, and fifteen public declarations and projections. The new
  `Definition537PhysicalRegularTailPlacementAnchor.permutationEquivChosenNormalizedRepresentative`
  helper obtains a carrier equivalence from the common factorial
  cardinality. The boundary deliberately retains its supported, dependent
  `realizedOrbitEquivChosenNormalizedPermutation` field. Cardinality does not
  determine physical alignment: on a finite orbit with two unequal values,
  composing an aligned equivalence with their swap preserves bijectivity but
  breaks the permutationwise equality. Remark 5.13 therefore forbids using
  the generic helper as a replacement.

The actual provenance module proves no paper-root realized-range or coverage
statement. Its older source-to-tail-marginal boundary remains explicit, as
does flattened actual-orbit summability. The upper-class criterion likewise
reformulates rather than inhabits the required envelope. The open frontier
still includes those analytic and physical inputs, the regular aligned orbit
and termwise physical equality, paper-root majorants, `FullFlow`, the
supported equation-(5.6) identity, equation (5.15), positivity, and the final
Proposition 5.12 theorem.

The integrated checkpoint passes a 9,144-job build, 488 umbrella imports, a
489-file trust audit, a 488-module/926-edge layer audit, 3,883 axiom-audited
declarations, and 6,036 blueprint declarations.

## 15. Canonical marginal and graded-summability provenance checkpoint

Three frozen modules reduce the current caller-facing boundary without
changing any paper carrier or theorem conclusion.

- `Proposition512Equation538PhysicalActualErrorSourceTailMarginalProvenance.lean`
  is frozen at SHA-256
  `5faff2768a1ac449882d2307e19957fb4ce1c7a02323aeb3c3a871b56c56c0c3`,
  339 lines, and exactly eight public declarations and projections. Its
  public inventory is
  `definition538PhysicalActualErrorNormalizedPlacement`,
  `definition538PhysicalActualErrorNormalizedAnchor`,
  `definition538PhysicalActualErrorNormalizedPermutationCardinalEquiv`, the
  three-field
  `Definition538PhysicalActualErrorCanonicalSourceTailMarginalResidualBoundary`,
  its `faithful`, `permutationTransport`, and
  `source_integral_eq_actualTailMarginal_integral` projections, and
  `Definition538PhysicalActualErrorCanonicalSourceTailMarginalResidualBoundary.toBoundary`.
  Physical support constructs the normalized placement and anchor. The
  cardinal equivalence is intentionally not used by `toBoundary`: it has no
  physical alignment content. The residual still asks for `Faithful`, the
  aligned transport to the exact generally nonconstant Remark-5.13 orbit,
  and the dependent placementwise integral equality indexed by that same
  transport.
- `Proposition512Equation539PhysicalActualErrorPaperRootSummabilityProvenance.lean`
  is frozen at SHA-256
  `99d22810a621cbc3623b4ca16282e7d22cb6e0a022a38cecb2b47db14dcf5df3`,
  192 lines, and exactly two public declarations. The theorem retains the
  same `z`, decomposition, realizations, density, and paper-root assembly:
  direct upper-class summability gives the equation-(5.34) unsigned upper
  orbit, and assembly domination gives the exact actual orbit. The smart
  constructor combines that theorem with the source-tail-marginal provenance
  constructor. A caller no longer passes flattened actual-orbit summability
  separately, but still supplies the upper data, the marginal physical
  boundary, the actual class-first boundary, and the complete assembly. No
  source-to-orbit final equality is used to prove summability.
- `Remark513Equation532UpperParticleCountGradedEnvelope.lean` is frozen at
  SHA-256
  `a7fb35be6a42380e9962490d1e349d1d6fab6a63ac082ec3f0cd4ee5b63a343a`,
  180 lines, and exactly two public theorems. The first is the exact
  nonnegative sigma-fiber summability equivalence for intrinsic particle-line
  count. The second turns bounds on every finite subsum of every count fiber
  into genuine fiber sums and closes the outer count series against a
  summable envelope. It assumes no `Countable` or `Finite` instance; taking
  the empty finite subset already derives envelope nonnegativity. It does not
  construct an envelope, and the analytic boundary's signed
  grand-canonical `n`-series remains a different object with no proved bridge.

The residual physical frontier is now sharper rather than discharged. It
contains the canonical marginal residual's faithfulness, aligned transport,
and dependent integral equality; an actual upper-class graded envelope; the
paper-root assembly's realized support, majorants, `FullFlow`, retained-lift,
chart, and integral--series data; the regular aligned termwise equality;
equation (5.15), positivity, and the final Proposition 5.12 theorem.

The final integrated checkpoint passes a 9,147-job build, 491 umbrella
imports, a 492-file trust audit, a 491-module/931-edge layer audit, 3,895
axiom-audited declarations, and 6,048 blueprint declarations.

## 16. Rigidity, aligned transport, and finite-quotient reduction checkpoint

Three frozen modules narrow the remaining internal boundary.

- `Proposition512Equation537Definition511TailResidualFaithfulnessRigidity.lean`
  is frozen at SHA-256
  `46365d5a838e7955bc5562ee33be89f0aa61e9baad678292ef8bffcbedcdbdd8`,
  142 lines, and exactly two public declarations:
  `Definition537PhysicalErrorTailPlacementAnchor.RootFixedLineAutomorphismRigid`
  and
  `Definition537PhysicalErrorTailPlacementAnchor.faithful_iff_rootFixedLineAutomorphismRigid`.
  The second declaration proves both directions of the exact equivalence.
  `Faithful` is neither assumed stronger than necessary nor weakened to
  setwise root preservation: every complete molecule-data automorphism which
  fixes each root line pointwise must act trivially on every particle line.
  Automorphism rigidity is not inhabited.
- `Proposition512Equation538PhysicalActualErrorPermutationTransportProvenance.lean`
  is frozen at SHA-256
  `8a37292c06137bc66c4eb19537b7f6cb0332700ffaef5213eb44f0f4007deb1b`,
  335 lines, and exactly six public declarations and projections:
  `definition538PhysicalActualErrorNormalizedPermutationTransport`,
  `definition538PhysicalActualErrorNormalizedPermutationTransport_relabeledPhysicalIso`,
  `Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary`,
  its `faithful` and
  `source_integral_eq_actualTailMarginal_integral` projections, and
  `Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary.toCanonicalResidualBoundary`.
  The canonical anchor is proved normalized privately. Its Definition-5.11
  equality with the chosen normalized representative supplies a molecule
  isomorphism, and equality of complete physical label sets upgrades the
  induced orbit transport to explicit physical isomorphisms for every
  permutation. This route does not use the arbitrary cardinal equivalence.
  The reduced residual retains only faithfulness and the exact dependent
  full-tail-to-iterated-tail integral identity.
- `Remark513Equation532UpperBoundedFiniteFibers.lean` is frozen at SHA-256
  `4fe1b111279f92d7432b2fbe1396727d9de76e8f9b50d0917ad79d32e7649c80`,
  104 lines, and exactly two public theorems:
  `definition511FError_finite_of_bounded_particleCount_fibers` and
  `definition511FErrorEquation532UpperSummable_of_bounded_particleCount_fibers`.
  A uniform particle-count bound plus finite fixed-count fibers only for
  counts at most that bound gives a finite total Definition-5.11 error
  quotient. The existing finite-index theorem then supplies upper-class
  summability without nonnegativity, a graded `tsum`, positive `epsilon`, or
  the unrelated signed Definition-4.8 analytic series.

The exact remaining obligations are: an inhabitant of root-fixed line
automorphism rigidity; the placement-specific coordinate identification,
measure preservation/Fubini step, operator compatibility, and integrability
needed together for the dependent source-integral equality; and the
Definition-5.7 proofs of the uniform count bound and finite normalized
fixed-count quotient fibers. These modules do not construct coverage,
`FullFlow`, equation (5.6), equation (5.15), positivity, or unconditional
Proposition 5.12.

The integrated checkpoint passes a 9,150-job build, 494 umbrella imports, a
495-file trust audit, a 494-module/935-edge layer audit, 3,905 axiom-audited
declarations, and 6,058 blueprint declarations.

## 17. Exact head-tail Fubini and Definition-5.7 particle bound checkpoint

Two frozen modules discharge independent parts of the current frontier.

- `Proposition512Equation538ConfigurationHeadTailFubini.lean` is frozen at
  SHA-256
  `dcae7cfe6bbb73dc2ed8e274f571576c7b5b53005caf9f07fac5757640fbf997`,
  182 lines, and exactly eight public declarations. It gives the measurable,
  measure-preserving equivalence
  `Configuration d (q + k) ~= Configuration d q x Configuration d k` for
  the literal first and last zero-based coordinate blocks. The forward
  formulas are explicit, both inverse block formulas are simp lemmas, and the
  complete inverse is exactly the existing `configurationAppendEquiv` and
  hence `appendConfiguration`. For an `Integrable` real-valued integrand, its
  Fubini theorem integrates the tail block inside and the head block outside,
  with the unnormalized product phase volume used in equation (5.38).
- `Remark513Equation532UpperDefinition57ParticleCountBound.lean` is frozen at
  SHA-256
  `503216381294728772088bb3503dbac7e679a227047a64f88a1a922bb7ba24b8`,
  169 lines, and exactly two public theorems:
  `definition537Definition511FErrorParticleCount_le` and
  `definition511FError_finite_of_particleCount_fibers`. Every exact
  Definition-5.7 component injects into its root lines, each component has at
  most `Lambda` exact deleted clusters, and each cluster has at most `Lambda`
  particle lines. After quotient induction this proves
  `|M|_p <= s * Lambda * Lambda`. Finite particle-count fibers only through
  that bound then imply finiteness of the complete Definition-5.11 error
  quotient.

The generic head-tail theorem does not yet prove the placement-specific
commuting square that connects a physical Definition-5.11 tail placement to
the contiguous zero-based blocks; operator compatibility and the required
integrability transport remain part of that dependent composite. The count
bound is now inhabited, but finiteness of each normalized fixed-count
Definition-5.11 quotient fiber is not. No representative enumeration and no
bridge to the signed Definition-4.8 analytic series is assumed. These
residuals remain internal and no unconditional Proposition 5.12 follows.

The integrated checkpoint passes a 9,152-job build, 496 umbrella imports, a
497-file trust audit, a 496-module/937-edge layer audit, 3,915 axiom-audited
declarations, and 6,068 blueprint declarations.

## 18. Physical normalized non-root Fubini checkpoint

`Proposition512Equation538PhysicalFixedRootNonrootFubini.lean` is frozen at
SHA-256
`eaad5df5e3e056f6d193f4ddc1c0c5756697651c11564e661c9b1e9b196bd3cb`,
401 lines, and exactly eight public declarations.  It restricts the physical
normalized labeling to an explicit
`NonrootLine M.data.layers ≃ Fin (lineCount-s)`, lifts this to a measurable
equivalence preserving the exact product phase volume, and proves its
coordinate formula.  The equivalence is read from physical labels; it is not
chosen from a cardinality equality.

The module also defines the fixed-root/head physical assembly and its literal
first-root/then-head standard coordinate form, proves the pointwise commuting
square, and combines it with the committed contiguous head-tail Fubini theorem.
The resulting endpoint rewrites a full `Configuration d ((lineCount-s)+k)`
integral as a non-root-outer, discarded-tail-inner molecule integral.  It has
one genuine `Integrable sourceIntegrand` premise and one explicit pointwise
operator/chart coherence premise, with no Tonelli fallback or totalized
nonsummable series.

This closes the coordinate and measure-preserving part of the actual marginal
frontier.  The exact ambient arithmetic cast, strict retained quotient-class
equality, sector/source operator coherence, and the application-specific
integrability proof remain open.  Root-fixed line rigidity, normalized
fixed-count quotient finiteness, coverage, `FullFlow`, equation (5.6),
positivity, equation (5.15), and unconditional Proposition 5.12 also remain
explicit.  The integrated checkpoint passes a 9,153-job build, 497 umbrella
imports, a 498-file trust audit, a 497-module/939-edge layer audit, 3,923
axiom-audited declarations, and 6,076 blueprint declarations.

## 19. Definition-5.7 tail-residual faithfulness closure

`Proposition512Equation537Definition511TailResidualFaithfulnessProved.lean`
is frozen at SHA-256
`f2454c8072d2ed3bb9804bbcf0bc7da4b7569ee6bf8cb8cc0acad0962784e393`,
480 lines, and exactly four public declarations:
`fixedLineActionPropagatesAcrossExactComponent`,
`rootFixedLineAutomorphismRigidAt_of_exactError`,
`anchor_rootFixedLineAutomorphismRigid`, and `anchor_faithful`.  Sixteen
edge-order, path, atom, port, and component-relation helpers are private.

The proof first recovers a canonical position for every edge in an oriented
line path.  A fixed line therefore fixes its edges and incident atoms.  Every
atom has exactly two bottom ports; fixing the branch on one incident line
forces the other branch and hence every other incident line to be fixed.
This statement propagates along the generated complete-component relation.
The exact-error clause that every component contains a root supplies a fixed
seed in each component and proves root-fixed line rigidity without an
additional placement premise.  Only the final theorem uses the previously
committed rigidity-to-faithfulness equivalence, so the proof is not circular.

The canonical actual source-tail marginal residual can now obtain its
`Faithful` field unconditionally from the exact-error anchor.  Its dependent
integral/operator identity remains the live boundary, together with the
strict retained-class and sector/source coherence, source integrability,
fixed-count quotient finiteness, coverage, `FullFlow`, and later paper
estimates.  The integrated checkpoint passes a 9,154-job build, 498 umbrella
imports, a 499-file trust audit, a 498-module/940-edge layer audit, 3,927
axiom-audited declarations, and 6,080 blueprint declarations.

## 20. One-field marginal residual and fixed-count finite coding

Three dependency-minimal modules are frozen.

- `Proposition512Equation538PhysicalActualErrorSourceTailMarginalFaithfulnessProved.lean`
  is frozen at SHA-256
  `032628860b53c8aaf2ce48308e2aa8c1e8178f4ddaf6fb07edc7cf5163054c8b`,
  182 lines, and one public declaration:
  `Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary.of_sourceIntegralEq`.
  Its premise is token-for-token the existing dependent integral-equality
  field under the constructed physical permutation transport.  Exact-error
  `anchor_faithful` fills the other field.  Private witnesses verify that the
  canonical residual and original source-tail marginal boundary follow with
  no additional premise.
- `Remark513Equation532FixedCountNormalizationFinite.lean` is frozen at
  SHA-256
  `8e6b90a900492be13762058a95ff11057d13383f4fffad625d692da94b476e10`,
  89 lines, and two public declarations: the literal normalized exact-error
  fixed-particle-count subtype and
  `definition511FError_fixedParticleCount_finite_of_normalized`.  Quotient
  representatives are exposed only locally inside the surjectivity proof;
  no quotient-wide representative choice is defined.
- `Remark513Equation532BoundedRawIncidenceFiniteCode.lean` is frozen at
  SHA-256
  `957b81e025c3f17603e98c97e6cee571e07d97919f22849a8dcb5817de203ccd`,
  197 lines, and two public declarations: `RawIncidenceWithBoundedCounts` and
  `rawIncidenceWithBoundedCounts_finite`.  A finite code records all six raw
  incidence functions after fixing the five carrier counts, and a fivefold
  finite sigma handles simultaneous bounds.

The live actual marginal boundary is now only the placementwise dependent
integral/operator equality.  The finite-index frontier still needs bounds on
the raw counts for exact representatives, followed by finite codes for layer,
initial-link, and normalized-label data.  In particular, the sufficient local
C-atom/recollision upper-bound criterion is not proved or registered here.
The integrated checkpoint passes a 9,157-job build, 501 umbrella imports, a
502-file trust audit, a 501-module/945-edge layer audit, 3,932 axiom-audited
declarations, and 6,085 blueprint declarations.

## 21. Canonical source-built actual marginal bridge

`Proposition512Equation538PhysicalActualErrorSourceTailMarginalFubini.lean`
is frozen at SHA-256
`77a14467b9e09470fd201055c825093034c50ec207f20c42c48ec2b9305edcff`,
1,308 lines, and exactly four public declarations: the placementwise
source-integrand/source-coherent-sector integrand equality, its integral
counterpart under `Integrable`, the constructor from the existing reindexing
boundary to the aligned residual, and the constructor from that reindexing
boundary to the original source-tail marginal bridge.

The private proof chain resolves the particle-count and ambient arithmetic
casts, identifies the strict retained quotient class through the physical
isomorphism, transports the source operator and output evaluation, proves the
root/head/tail configuration square, and applies the physical normalized
non-root Fubini theorem in the exact non-root-outer, discarded-tail-inner
order.  The required placement integrability is not a new field: it is
`(reindexing.integration (p-s+k)).actualError_term_integrable` at the literal
normalized placement.

Thus the original boundary consumed by the finite placement-sum theorem is
now inhabited for the canonical sector family built from `sources`,
`unsignedBlocks`, and its sector boundaries.  The theorem does not convert an
arbitrary sector family, nor infer coverage, `FullFlow`, equation (5.6), or
orbit constancy.  The remaining actual-error work lies after this bridge in
support/full-flow, upper-class, and global assembly obligations.  The
integrated checkpoint passes a 9,158-job build, 502 umbrella imports, a
503-file trust audit, a 502-module/948-edge layer audit, 3,936 axiom-audited
declarations, and 6,089 blueprint declarations.

## 22. Canonical bridge-family and fixed-class orbit consumers

`Proposition512Equation538PhysicalActualErrorCanonicalBridgeDownstream.lean`
is frozen at SHA-256
`0e960c667b3a3a6eadb1964cf6218087c1c99c8c6c87e756e21fd928bf711c09`,
222 lines, and exactly four public declarations.  The first turns one
integrated normalized-tail reindexing boundary into the canonical
source-tail marginal bridge family with the exact dependency order
`forall class, support class, k`.  The second applies the existing finite
placement theorem and identifies one shifted fixed-`k` source term with the
complete physical permutation orbit of actual factorial tail marginals.

The third combines that family with an existing strict physical post-`L1`
Tonelli assembly to construct the fixed-class
`Definition539PhysicalActualErrorSourceOrbitBridgeBoundary`.  The fourth
proves
`epsilon^(s*(d-1)) * tsum_k shiftedTerm = sum_permutation actualOrbit`.
The finite orbit retains the unique `1/(|M|_p-s)!` factor, each tail term
retains `1/k!`, and the root rescaling appears exactly once.

No new assembly inhabitant is produced.  Physical majorants, retained-lift
Tonelli data, realization chart, tail integrability, and non-root
integral--series interchange remain inside the supplied assembly; the
paper-root construction still exposes realized support and `FullFlow`.
Flattening over all error classes still separately needs orbit summability.
The integrated checkpoint passes a 9,159-job build, 503 umbrella imports, a
504-file trust audit, a 503-module/950-edge layer audit, 3,940 axiom-audited
declarations, and 6,093 blueprint declarations.

## 23. Bounded normalized finite code and exact C-atom reduction

`Remark513Equation532BoundedSingleLayerNormalizedFiniteCode.lean` is frozen
at SHA-256
`976d138d53d596c7e677816a93b32c88c419f72b6ee3977f4a312b472f96467a`,
391 lines, four public carrier abbreviations, and seven public theorems.  The
four carriers are the fixed-raw single-layer data, fixed-image normalized
labels, the five-count-bounded single-layer normalized labeled molecules, and
their exact-error normalized fixed-count subtype.  The seven theorems prove
finiteness of single-layer data, initial-link data, normalized labels, the two
bounded combined carriers, the normalized exact carrier under five uniform
raw count bounds, and finally the corresponding Definition-5.11 quotient
fiber under those same explicit bounds.

The dependent code is complete at its stated boundary.  Equality of
single-layer bounds is established before comparing dependent atom, start,
and finish-layer fields; the physical-finish versus root-sentinel choice is
recorded literally.  The combined code retains raw incidence, `LayerData`,
`InitialLinkData`, and the complete injective line labeling.  Proof-valued
well-formedness fields are discarded only by proof irrelevance.  The final
quotient transfer uses the existing normalization surjection and defines no
global representative selector.

`Remark513Equation532Definition57CAtomRecollisionReduction.lean` is frozen at
SHA-256
`7478569b516087f51fc07d0dcf9513434b52c4fcf60fc178066ced8f87f79d53`,
169 lines, two public carriers, and three public theorems.  Its carriers are
the literal retained-C-atom bottom branches and the literal exact-cluster
particle lines.  Its first theorem identifies the desired C-atom upper bound
with the finite incidence inequality.  Its second identifies the
particle--recollision equality, including the literal graph-component term,
with the exact bottom-branch double count.  Its third derives the upper bound
from a literal bottom-branch equivalence on the non-C-empty branch and handles
the C-empty branch internally.

That equivalence is a sufficient condition, not an inhabited result.  The
remaining local gap is the existence and uniqueness of the traversal-first
C-atom on each relevant cluster line and exhaustivity of the classification
by the bond immediately below or the bottom-most line branch.  Thus the five
raw bounds remain explicit in the finite-code endpoint, and neither the
C-atom estimate nor fixed-count finiteness has been proved unconditionally.

The integrated checkpoint passes a 9,161-job build, 505 umbrella imports, a
506-file trust audit, a 505-module/953-edge layer audit, 3,956 axiom-audited
declarations, and 6,109 blueprint declarations.

## 24. Fixed-count raw counts from one collision-atom bound

`Remark513Equation532FixedCountRawCountReduction.lean` is frozen at SHA-256
`21234fbe21c708dbab39be71d205e4e14b1c6e885b6cf16b8b83ca9d1dbc39d9`,
270 lines, and exactly two public theorems.  For a fixed particle count `p`
and a collision-atom bound `B`, it proves
`atom <= B+p`, `port <= 4*(B+p)`, `edge <= 4*(B+p)+p`, `line <= p`, and
`link <= choose (p+1) 2`.  The proof uses the exact-cluster forest for the
overlap-atom bound, the literal atom partition and valence, an injective
edge-to-port-or-line code, and injective initial-link endpoint pairs.

The second theorem feeds those five bounds into the committed normalized
finite code and proves the Definition-5.11 fixed-count quotient fiber finite
from a single uniform collision-atom bound.  That bound is not inhabited,
and no C-atom/recollision criterion is assumed or advertised as proved.
Thus the unique remaining count obstruction is the total collision-atom
bound, whose current exact local reduction is the literal cluster
bottom-branch incidence problem.

The integrated checkpoint passes a 9,162-job build, 506 umbrella imports, a
507-file trust audit, a 506-module/954-edge layer audit, 3,958 axiom-audited
declarations, and 6,111 blueprint declarations.

## 25. Literal bottom branches and the finite equation-(5.32) class sum

Three frozen modules close the previously explicit combinatorial obstruction:

1. `Remark513Equation532Definition57BottomBranchEquiv.lean` (1,173 lines,
   SHA-256
   `87e628a2eadc92dc220b9b62927e51281952e0860af6b2c405404a0dfc5a37d5`)
   exposes exactly
   `Boltzmann.HardSphere.definition57ExactClusterBottomBranchEquiv` and
   `Boltzmann.HardSphere.definition57ExactClusterCAtom_card_le_particle_add_recollision_toNat`.
   Its forward and inverse maps retain the actual oriented line traversal,
   bottom C-port, maximal O-segment, post-deletion bond, and particle line.
   The equivalence is not obtained from a cardinality equality.  It proves the
   unconditional local estimate
   `#C <= particleNumber + recollisionNumber.toNat` for every exact cluster.
2. `Remark513Equation532Definition57GlobalCollisionBound.lean` (177 lines,
   SHA-256
   `7189735fddb4bed59bb9877478c7f3dabea6501bbe4c2abd3ff112fea696f57c`)
   exposes exactly
   `Boltzmann.HardSphere.definition57Exact_collisionAtoms_card_le_particle_mul_Lambda_add_Gamma`.
   An actual bottom port assigns each C atom to an exact cluster, an explicit
   owner-fiber equivalence identifies the fiber with that cluster's C atoms,
   and line ownership bounds the number of exact clusters by `p`.  The result
   is the uniform representative bound
   `collisionAtoms.card <= p * (Lambda + Gamma)`.
3. `Remark513Equation532Definition511FiniteSummability.lean` (77 lines,
   SHA-256
   `0bcbc43fd5a0a27b73e0fbc8c943e766364423def1546ac38db0b91aa788a53b`)
   exposes exactly
   `Boltzmann.HardSphere.definition511FError_fixedParticleCount_finite`,
   `Boltzmann.HardSphere.definition511FError_finite`, and
   `Boltzmann.HardSphere.definition511FErrorEquation532UpperSummable`.
   The first theorem supplies the explicit bound above to the normalized
   finite-code reduction; the second assembles all fixed-count fibers under
   the paper-derived particle cap; the third applies finite-index summability
   at a fixed paper root.

The resulting fixed-`z` summability theorem has no remaining combinatorial
premise.  It deliberately retains the exact realization family, naturality
family, density evolution, density-invariance proof, and integrable family.
It therefore does not itself provide those analytic or physical inputs and
does not automatically construct equation (5.6), `FullFlow`, or Proposition
5.12.  The integrated checkpoint passes a 9,165-job build, 509 umbrella
imports, a 510-file trust audit, a 509-module/959-edge layer audit, 3,964
axiom-audited declarations, and 6,117 blueprint declarations.

## 26. Finite dependent-orbit adapters

The finite Definition-5.11 quotient also makes the complete dependent
Remark-5.13 error-orbit index finite: each normalized representative has a
finite nonroot-permutation fiber.  The following three frozen adapters use
this fact through `Summable.of_finite` rather than routing flattened-orbit
summability through equation (5.34):

1. `Proposition512Equation539PhysicalPaperRootStrictFiniteSummabilityClosure.lean`
   (180 lines, SHA-256
   `cd25a904de931f82576001cc87de18bcabc6d2172a57bbf46c7dc7daba7830bb`)
   exposes exactly
   `Boltzmann.HardSphere.definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges_finiteUpperClass`
   and
   `Boltzmann.HardSphere.definition512Equation533_of_strictPaperRootSourceBridges_finiteUpperClass`.
   The global closure takes only the regular and actual source bridges plus
   the upper integrable family.  The conditional equation-(5.33) theorem
   still retains equation (5.15), density covariance, regular integrability,
   upper naturality, and upper integrability, since these define its signed
   and direct upper terms.
2. `Proposition512Equation539PhysicalActualErrorPaperRootFiniteSummabilityProvenance.lean`
   (79 lines, SHA-256
   `c0a6dc7a187e24d0c1994b6ccd101e0d411b65faf13d8d84fc66801bb8e8df82`)
   exposes exactly
   `Boltzmann.HardSphere.definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit`.
   Its explicit provenance is only `classFirst` and the exact
   source-tail-marginal bridge for every class, support, and tail count.  It
   fills flattened actual-orbit summability internally and does not construct
   the supplied assembly, `FullFlow`, or any coverage theorem.
3. `Proposition512PhysicalConcreteRecurrenceFiniteSummability.lean` (96
   lines, SHA-256
   `8b0df56ad05f616358f56acd6e84ccc7f6924e77cce8a2572c4b72d6c1d6d2a3`)
   exposes exactly
   `Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_finiteErrorClasses`.
   It removes only the former all-roots upper summability premise from the
   recurrence constructor; source assembly, equation (5.15), density
   covariance, regular integrability, upper naturality, and upper
   integrability remain explicit.

These adapters remove redundant summability obligations, not the physical or
analytic boundaries of the recurrence.  Proposition 5.12 is still
conditional.  All three modules pass their strict trust-zero,
warnings-as-errors, target-build, permitted-axiom, private-surface,
import-layer, and hygiene checks.  The integrated checkpoint passes a
9,168-job build, 512 umbrella imports, a 513-file trust audit, a
512-module/967-edge layer audit, 3,968 axiom-audited declarations, and 6,121
blueprint declarations.

## 27. Generic actual source-orbit finite adapter

`Proposition512Equation539PhysicalGlobalActualErrorFiniteSummabilityProvenance.lean`
is frozen at 82 lines and SHA-256
`1f6d90de131bb03cd3fd8ee65ee7c4a5c8cc9776d3a9e5ec4dc81b87539c7d31`.
It exposes exactly
`Boltzmann.HardSphere.definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit`.

The constructor takes the existing global normalized-tail reindexing
boundary and the exact source-tail-marginal bridge for every error class,
physical support, and tail count `k`.  It uses that one reindexing boundary
in every fixed-class source-orbit bridge.  The complete dependent actual
orbit is finite because its Definition-5.11 base and every nonroot-
permutation fiber are finite, so `Summable.of_finite` removes the formerly
separate global `orbit_summable` field from the caller's obligations.

All anchor, faithfulness, permutation-transport, integral-equality, and
source-reindexing content remains inside the supplied provenance.  The
adapter does not construct the post-`L1` assembly, `FullFlow`, coverage, or a
regular-orbit boundary, and it does not close Proposition 5.12.  Strict and
independent audits pass.  The integrated checkpoint passes a 9,169-job build,
513 umbrella imports, a 514-file trust audit, a 513-module/969-edge layer
audit, 3,969 axiom-audited declarations, and 6,122 blueprint declarations.

## 28. Regular Definition-5.11 finiteness and finite-orbit provenance

`Remark513Equation532Definition511RegularFinite.lean` is frozen at 264
lines and SHA-256
`901c3fb9aa54730a5addf50fef5278f0e936ce9c39573687a0430694f8bd90ee`.
Its only public declaration is
`Boltzmann.HardSphere.definition511F_finite`; all nine supporting declarations
are private.  The proof normalizes every fixed-count regular representative,
injects the normalized carrier into the generic bounded single-layer code,
uses the common exact cluster and forest conditions for the raw counts, and
assembles the fibers under the bound `s * Lambda * Lambda`.  The regular
strict component inequality `< Lambda` is sufficient.  No error-only
saturation witness and no additional positivity assumption enter the proof.

`Proposition512Equation539PhysicalRegularFiniteSummabilityProvenance.lean`
is frozen at 164 lines and SHA-256
`1fcdbf16cf93c2965c7e1e1104a5b78df64a219d8576d190bd73322d75115265`.
It exposes exactly
`Boltzmann.HardSphere.Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary.of_finiteClasses`
and
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary.of_finiteClasses`.
The generic adapter preserves `reindexing` and the complete `classBridge`
family.  The paper-root adapter preserves `classFirst`, aligned permutation
transport, supported physical term equality, off-support vanishing,
Penrose-series compatibility, and the integral--series interchange boundary.
Each adapter fills only its flattened regular-orbit summability field with
`Summable.of_finite`.

The natural-number tail parameter `k` remains an infinite summation problem,
and all physical realization, source, support, transport, integral, and
interchange premises remain explicit.  There is intentionally no third
finite-summability assembly API: the concrete source assembly already
contains the generic global bridge.  Strict and independent audits pass; the
integrated checkpoint passes a 9,171-job build, 515 umbrella imports, a
516-file trust audit, a 515-module/974-edge layer audit, 3,972 axiom-audited
declarations, and 6,125 blueprint declarations.  Proposition 5.12 is still
conditional.

## 29. Pointwise, concrete-source, and high-level finite adapters

Three frozen modules expose exactly five new constructors.

1. `Proposition512Equation533PhysicalConcreteSourceFiniteSummability.lean`
   is frozen at 75 lines and SHA-256
   `9fea4fe838663ee1d43edee436d22bbf3aabd74927eecb17088dd09c5049d4b7`.
   It exposes
   `Boltzmann.HardSphere.Definition512Equation533PhysicalConcreteSourceBoundary.of_finiteErrorClasses`.
   At a fixed paper root this fills only `upperOrbitSummable`; equation
   (5.15), density covariance, regular integrability, upper naturality, and
   upper integrability remain inputs.
2. `Proposition512Equation539PhysicalConcreteSourceOrbitFiniteSummabilityProvenance.lean`
   is frozen at 86 lines and SHA-256
   `2359b10f989c807deae60f1f2e24efef8d335e8f6b7b8f636cc55b28428e72ca`.
   It exposes
   `Boltzmann.HardSphere.Definition539PhysicalConcreteSourceOrbitAssemblyBoundary.of_finiteClasses`.
   The common reindexing boundary, all regular class bridges, and every
   supported actual source-tail-marginal bridge remain explicit.
3. `Proposition512PhysicalConcreteRecurrenceHighLevelFiniteSummability.lean`
   is frozen at 203 lines and SHA-256
   `018a027cc28b0f95d64c640b5efb9be30a577814bfc692a86cb926eea5da4c35`.
   It exposes exactly
   `Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_equation529Factorized_permutationEquivariant_finiteErrorClasses`,
   `Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_equation529ExactSectors_finiteErrorClasses`,
   and
   `Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_canonicalBoundedExactSectors_finiteErrorClasses`.

The three high-level recurrence routes retain their factorized, sectorwise,
or canonical equation-(5.29) data and all `sourceAssembly`, equation-(5.15),
density, regular-integrability, upper-naturality, and upper-integrability
requirements.  Across all five APIs, finite dependent orbits remove only
outer class--permutation summability.  The infinite `k` series, classwise
source provenance, `actualAssembly`, `FullFlow`, support or placement
coverage, and the other physical and analytic boundaries are unchanged.
The existing Proposition-5.12 theorem is the endpoint and remains
conditional.

The integrated checkpoint passes a 9,174-job build, 518 umbrella imports, a
519-file trust audit, a 518-module/983-edge layer audit, 3,977 axiom-audited
declarations, and 6,130 blueprint declarations.

## 30. Source-coherent actual and uniform source-assembly provenance

`Proposition512Equation539PhysicalActualErrorPaperRootSourceCoherentFiniteSummabilityProvenance.lean`
is frozen at 161 lines and SHA-256
`15921f3af91c534b1308b481cd5906cba2d555c0d50015ba36301781e0f31865`.
It exposes only
`Boltzmann.HardSphere.definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_classFirst_finiteOrbit`;
the two local adapters are private.  Its only explicit argument is the
paper-root actual `classFirst` boundary.  The indexed post-`L1` assembly stays
implicit and unchanged, including `realizedSupport`, `paperRootMajorants`,
`fullFlow`, the retained-lift Tonelli bridge, the realization chart, tail
integrability, and nonroot integral--`tsum`.  Fixed-tail integrability in
`classFirst` feeds the established source-coherent Fubini theorem, and finite
error classes supply the flattened actual-orbit summability field.

`Proposition512Equation539PhysicalConcreteSourceOrbitAssemblyFamily.lean` is
frozen at 82 lines and SHA-256
`a8fe27432c8d2c551afa5acf606ec0e8eb0b3d1a3a00d9a34ab751f50b17cdcc`.
It exposes only
`Boltzmann.HardSphere.definition539PhysicalConcreteSourceOrbitAssemblyFamily_of_sourceCoherentReindexing_finiteClasses`.
Its exact remaining inputs are `reindexing : ∀ z, ...` and
`regularClassBridge : ∀ z definition511Class, ...`.  It derives the complete
actual source-tail-marginal family and fills both outer dependent-orbit
summability fields.

These adapters do not construct either assembly, the reindexing family,
`FullFlow`, regular source-orbit bridges, or support or placement coverage.
They do not discharge the infinite tail-count series or the remaining
equation-(5.15), density, naturality, and integrability boundaries.  The
Proposition-5.12 endpoint remains conditional.

The integrated checkpoint passes a 9,176-job build, 520 umbrella imports, a
521-file trust audit, a 520-module/987-edge layer audit, 3,979 axiom-audited
declarations, and 6,132 blueprint declarations.

## 31. Actual-half provenance for the rootwise equation-(5.38) boundary

`Proposition512Equation538PhysicalIntegratedNormalizedTailReindexingActualProvenance.lean`
is frozen at 227 lines and SHA-256
`e33bfff6d43baf99a2ec2f4b8b5fbf929bb83f6b0ac19f2988525d9ab12b95d1`.
It exposes only
`Boltzmann.HardSphere.Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRootActual`;
its two transport helpers are private.

Given `actualClassFirst`, the constructor copies its fixed-tail actual
integration data, upgrades its support-conditional covariance to broad
actual covariance using emptiness of unsupported placement fibers, and
transports its shifted product-norm summability to the ambient actual
`(n,class)` carrier.  This removes the duplicated actual half of the broad
reindexing interface without changing any source term, subset, normalization,
or tail shift.

The remaining explicit interface is precisely the five broad regular
obligations: fixed-tail carrier countability, term integrability,
integrated-norm summability, aggregate covariance, and ambient product-norm
summability.  The realized regular class-first boundary ranges only over
source-supported placements and supplies no automatic broad coverage or
off-support termwise equality, so it cannot fill these obligations.  Infinite
tail-count `k` summability and the remaining physical and analytic inputs are
still genuine premises; Proposition 5.12 remains conditional.

The integrated checkpoint passes a 9,177-job build, 521 umbrella imports, a
522-file trust audit, a 521-module/988-edge layer audit, 3,980 axiom-audited
declarations, and 6,133 blueprint declarations.

## 32. Broad regular finite carrier and class-first provenance

`Proposition512Equation537PhysicalRegularPairTailFinite.lean` is frozen at
580 lines and SHA-256
`a47ed79aa8c846ea37e69c007d15f169fd4af06ebcd3dad4ba0b0b7f02ffa7a8`.
It exposes exactly
`Boltzmann.HardSphere.definition537PhysicalRegularPairTailFiberIndex_finite`
and
`Boltzmann.HardSphere.definition510Equation526PhysicalRegularPairClass_finite`;
its thirty-two supporting declarations are private.  The broad fixed-tail
index is finite by an explicit bounded code for the physical discarded
one-layer C-molecule together with the existing finite class, subset, and
placement layers.  The strict pair-class result is transported through the
already proved pair-to-tail equivalence, not through a bare cardinal
argument.

`Proposition512Equation538PhysicalPaperRootRealizedRegularBroadProvenance.lean`
is frozen at 579 lines and SHA-256
`84683f34a1edd7b45cfd8327e41412dc614e2d1024756e34232cf849a96c20e1`.
It exposes exactly three declarations and has four private helpers.  The
bridge
`Boltzmann.HardSphere.definition537PhysicalRegularIntegratedSubsetSourceTerm_eq_paperRootRealizedFactorized`
rewrites every broad subset term as the realized factorized placement
series by the canonical zero extension, including termwise vanishing outside
the paper-root range.  Consequently an existing paper-root regular
`classFirst` boundary now provides
`Boltzmann.HardSphere.Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.regularCovariance`
and
`Boltzmann.HardSphere.Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.regular_product_norm_summable`
on the broad ambient carriers without a coverage assumption.

The next honest chain remains R2 termwise `Integrable` followed by R3
fixed-tail summability of integral norms.  Finite fixed-tail indices make a
summability proof combinatorial after the term family has been constructed,
but the corresponding constructor is not yet production-complete and is not
claimed here.  No support coverage or cardinal shortcut is used.  Infinite
tail-count `k` control, the remaining physical inputs, and Proposition 5.12
remain conditional.  Final integrated metrics are intentionally omitted at
this checkpoint.

## 33. Complete paper-root construction of the broad equation-(5.38) boundary

`Proposition512Equation538PhysicalPaperRootBroadReindexingProvenance.lean`
is frozen at 187 lines and SHA-256
`c2a9daa1af46b160219ad1d80a0b5f4fa05a9620f060b855a283e3ac06f3a060`.
It exposes exactly
`Boltzmann.HardSphere.Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.regular_term_integrable`
and
`Boltzmann.HardSphere.Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRoot`;
its countability and finite-summability helpers are private.

The full constructor takes only `regularClassFirst` and `actualClassFirst`.
For a broad regular fixed-tail index, its term is the supplied integrable
realized term when the underlying pair lies in the exact paper-root range,
and is identically zero by the canonical equation-(5.17) extension otherwise.
The frozen broad finite-carrier theorem then gives both countability and
integrated-norm summability, the earlier broad-provenance module gives regular
covariance and ambient product-norm summability, and `of_paperRootActual`
fills the actual fields.  This production result supersedes the immediately
preceding historical note: R2 and R3 are closed without a coverage premise.

The infinite-`k` series is still the summability datum inside the supplied
class-first boundaries; no finite-tail argument proves it.  The
`classFirst`, factorization, integration, `localOrbit`, and `actualClassFirst`
physical provenance remains supplied.  No broad/realized carrier coverage or
cardinality transport is introduced.  The regular fixed-class bridge,
source assembly, `FullFlow`, and Proposition 5.12 remain conditional.  The
integrated checkpoint passes a 9,180-job build, 524 umbrella imports, a
525-file trust audit, a 524-module/996-edge layer audit, 3,987 axiom-audited
declarations, and 6,140 blueprint declarations.

## 34. Direct paper-root equation-(5.39) physical-orbit assembly

`Proposition512Equation539PhysicalPaperRootBroadOrbitAssembly.lean` is frozen
at 242 lines and SHA-256
`4b2a8d353f6fea3168dfee5fa96dcca468d083739b998cab8fb91c02f290a851`.
It exposes only
`Boltzmann.HardSphere.definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootClassFirst`;
its supporting regular source-series theorem is private.

This theorem derives the broad normalized-tail reindexing boundary from
`regularBridge.classFirst` and `actualClassFirst`, then constructs the
existing `Definition512Equation539PhysicalOrbitAssemblyBoundary` directly.
On the regular branch, exact class-first/ambient reindexing returns to the
original integrated regular source before the support-aware bridge identifies
that source with the complete flattened post-`L1` Remark-5.13 orbit.  Hence
the generic regular fixed-class `classBridge` family is no longer needed by
this route, and no nonconstant orbit is replaced by a representative or a
cardinality factor.  On the actual branch, the common broad boundary and the
supplied physical Tonelli assembly construct the source-tail marginal family;
finite error classes supply its flattened-orbit summability.

The theorem reuses the existing equation-(5.39) consumer and leaves the
source-derived actual-error orbit literal, so it introduces no duplicate
equation-(5.33) endpoint.  It assumes no broad/realized placement coverage,
cardinality transport, or orbit constancy.  `regularBridge` and
`actualAssembly` remain supplied; regular flattened-orbit summability remains
carried by `regularBridge`, whereas the actual counterpart is derived
internally.  The support bridge's physical alignment, Penrose--`tsum`, and
integral--`tsum` data, the actual class-first provenance, `FullFlow`, and the
remaining physical and analytic boundaries are still upstream obligations.
Proposition 5.12 remains conditional.  The integrated checkpoint passes a
9,181-job build, 525 umbrella imports, a 526-file trust audit, a
525-module/1,001-edge layer audit, 3,988 axiom-audited declarations, and
6,141 blueprint declarations.

## 35. Minimal equation-(5.33) consumer and actual-error paper-root adapters

Three source modules are frozen at this handoff.  First,
`Proposition512Equation533PhysicalOrbitAssemblyConsumer.lean` has 120 lines,
SHA-256
`7fbd184a634ff62278474c1b516511f3fc3942cbb2b3b8708f19cea8d814a1d9`,
and exactly one public theorem:
`Boltzmann.HardSphere.Definition512Equation533PhysicalConcreteSourceBoundary.equation533_of_physicalOrbitAssembly`.
The theorem factors the equation-(5.33) consumer through the exact
`Definition512Equation539PhysicalOrbitAssemblyBoundary`.  It preserves the
same normalized equation-(5.15), density invariance, regular and upper
integrability, upper naturality and summability, literal source-derived
actual-error orbit, and domination conclusion.  It neither strengthens the
conclusion nor creates a duplicate equation-(5.33) endpoint; it only removes
the stronger concrete-source provenance requirement from the consumer.

Second,
`Proposition512Equation538PhysicalPaperRootActualErrorFiniteClassFirst.lean`
has 109 lines, SHA-256
`e0ab3e58bcfced786feee2addf1ac6ca7619f9bffcba17864ea2d8a7a693cd9d`,
two public theorems, and one private helper.  The public APIs are
`Boltzmann.HardSphere.definition537PhysicalActualErrorRetainedTailIndex_finite`
and
`Boltzmann.HardSphere.Definition538PhysicalPaperRootActualErrorClassFirstBoundary.of_termIntegrable`.
They prove that the complete retained actual-error carrier is finite for a
fixed ambient tail count and use that fact to fill the corresponding
countability and integral-norm-summability fields.  The constructor still
takes termwise `Integrable`, support-conditional covariance, and shifted
class-by-tail product-norm summability.  In particular, fixed-`n` finiteness
does not prove the infinite-`k` estimate.

Third,
`Proposition512Equation538PhysicalActualErrorPaperRootBroadTonelliAdapter.lean`
has 497 lines, SHA-256
`5b86cceb654f13b1917e8391ad9a013f102657609640d6317d3200bc6cb2224a`,
and exactly two public declarations:
`Boltzmann.HardSphere.Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary.of_paperRoot`
and
`Boltzmann.HardSphere.definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootAssemblies`.
The first extends the realized paper-root discarded block by zero off the
exact forward range, transports the existing equation-(5.6) identity and
Tonelli data, and constructs the generic actual-error assembly.  The second
feeds that assembly, an actual class-first boundary, and the support-aware
regular bridge into the existing direct paper-root equation-(5.39) route.

The Tonelli adapter retains both a supplied paper-root assembly and an
explicit duplicate-free `broadEnumeration` of each complete strict physical
error-complement fiber.  It does not infer this enumeration from the realized
fiber.  There is no placement coverage, carrier-cardinality substitution,
surjectivity, or Remark-5.13 orbit-constancy claim, and no new `FullFlow`
input is manufactured.  The regular support bridge and its physical and
analytic residual fields, termwise actual integrability, infinite-tail
summability, remaining `FullFlow` provenance, and Proposition 5.12 remain
conditional.  The integrated checkpoint passes a 9,184-job build, 528
umbrella imports, a 529-file trust audit, a 528-module/1,006-edge layer audit,
3,993 axiom-audited declarations, and 6,146 blueprint declarations.

## 36. Unconditional broad actual-error complement enumeration

The shared finite-carrier module
`Proposition512Equation537PhysicalRegularPairTailFinite.lean` is refrozen at
733 lines and SHA-256
`575e1c5f527a6c502584ac0737ded8ad65bc6e8356acd083449dab93bc7b4a60`.
It has three public theorems and thirty-eight private helpers.  The only new
public theorem is
`Boltzmann.HardSphere.definition510Equation517PhysicalErrorDiscardedComplementFiber_finite`;
the signatures and meanings of
`Boltzmann.HardSphere.definition537PhysicalRegularPairTailFiberIndex_finite`
and
`Boltzmann.HardSphere.definition510Equation526PhysicalRegularPairClass_finite`
are unchanged.  The new endpoint proves finiteness of the exact quotient
fiber over an arbitrary broad physical error retained class.  The common
anchored discarded representative, its bounded incidence and labeling code,
and every error-specific representative and quotient-surjection helper remain
private.

`Proposition512Equation538PhysicalActualErrorPaperRootBroadTonelliAdapter.lean`
is refrozen at 521 lines and SHA-256
`da9dd8425474e242c8d8a89e7d319155d501efdcede41276b147ce389f57b000`.
Its public surface remains the two same-named declarations
`Boltzmann.HardSphere.Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary.of_paperRoot`
and
`Boltzmann.HardSphere.definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootAssemblies`;
it has nine private helpers.  This state supersedes the earlier 497-line
SHA-256
`5b86cceb654f13b1917e8391ad9a013f102657609640d6317d3200bc6cb2224a`:
both public signatures have dropped the explicit `broadEnumeration` input.

Internally the adapter constructs a `Fintype` from the unconditional finite
theorem and packages the exact equivalence from `Fin card` to that same
literal broad fiber as a private `Definition55FiniteEnumeration`.  It does
not enumerate the broad fiber by transporting the realized enumeration and
does not infer realized-to-broad coverage, carrier surjectivity, or a
cardinality-only replacement.  The paper-root block remains extended by zero
outside its exact forward range, so the existing majorant, sector equality,
Tonelli, chart, and integral--series proofs are reused without changing their
mathematical targets.

The paper-root actual assembly, actual class-first boundary, and support-aware
regular bridge remain supplied.  Termwise actual integrability, infinite-`k`
summability, the regular support bridge's physical and analytic residuals,
remaining `FullFlow` provenance, and Proposition 5.12 are still conditional.
The refrozen checkpoint passes a 9,184-job build, 528 umbrella imports, a
529-file trust audit, a 528-module/1,007-edge layer audit, 3,994 axiom-audited
declarations, and 6,147 blueprint declarations.

## Current fixed-head and canonical-transport handoff

The next actual-error analytic frontier now has a strict positive endpoint.
`Proposition512Equation538PhysicalPaperRootActualErrorTailSliceIntegrability.lean`
is frozen at 184 lines and SHA-256
`53aeca550f2f28a1a8cc2421b5bde2916f86260b3934f59fea82c51827257855`.
Its sole public theorem is
`Boltzmann.HardSphere.definition538PhysicalActualErrorCanonicalPlacement_tailSlice_integrable_of_paperRoot`;
two implementation helpers are private.  For every supported actual-error
class, discarded count, normalized-anchor permutation, and fixed nonroot
head, it transfers the paper-root assembly's tail integrability to the exact
literal source-tail slice through the existing source-coherent pointwise
identity.

Do not use this theorem as a full-tail integrability premise.  It supplies
only slice `Integrable`.  The paper's pages 48--49 reorder sums and cite
Proposition 4.5(4) for `L1` invariance, but do not infer the integral of the
joint norm from an already integrated signed marginal.  The safe next
analytic bridge must control the nonroot integral of the discarded-tail
norm, normally by Tonelli and a nonnegative product majorant.  A separate
exact bridge is still needed to transport individual terms from a canonical
normalized subset and placement to arbitrary admissible subsets and honest
placements under the root-fixed normalization permutation.  Aggregate
subset equality after integration is not a substitute for this termwise
covariance.

The regular indexing frontier has also advanced.
`Proposition512Equation539PhysicalRegularCanonicalNormalizationTransportProvenance.lean`
is frozen at 279 lines and SHA-256
`0460da3fe35c4b32b3f5e2b5778647237f9283a864548c1f7111799cc934c174`.
It has two public definitions and eight private helpers.  The public
`Boltzmann.HardSphere.regularCanonicalNormalizationPermutationTransport`
first normalizes the anchor with definitionally unchanged molecule data,
then uses same-class provenance, an exact Definition-3.3 isomorphism, and
equality of complete normalized physical-label sets to transport the
nonroot-permutation carrier.  No `Fintype.card`, `Nat.card`, or arbitrary
cardinality equivalence is used.

The public constructor
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary.of_canonicalNormalization_finiteClasses`
fills only this indexing transport and flattened-target summability from
finite regular classes.  Continue to supply the exact class-first boundary
and the four unchanged residual groups: supported physical placement
equality, off-support target zero, Penrose `tsum` compatibility, and
permutationwise integral--`tsum` interchange.  No support coverage,
placement constancy, or new analytic interchange follows.  Joint
actual-error `L1`, termwise normalization covariance, these four regular
residuals, and Proposition 5.12 remain open or conditional.
The integrated checkpoint passes a 9,186-job build, 530 umbrella imports, a
531-file trust audit, a 530-module/1,011-edge layer audit, 3,997
axiom-audited declarations, and 6,150 blueprint declarations.

## Canonical joint-L1 handoff

The canonical actual-error full-tail step is now isolated in
`Proposition512Equation538PhysicalPaperRootActualErrorCanonicalJointL1.lean`,
frozen at 276 lines and SHA-256
`af9619fedcd05fc2474d747e93f5077e3f22bc8bb6d2b05c333aa044e341396b`.
Its only public declaration is
`Boltzmann.HardSphere.definition538PhysicalActualErrorCanonicalPlacement_fullTail_integrable_of_jointMeasurable_normMarginal`;
its three supporting lemmas are private.

The theorem uses the exact ordered head-tail product and literal product
volume.  The previously proved paper-root fixed-head slices discharge every
slice-integrability obligation.  What remains explicit is precisely joint
`AEStronglyMeasurable` for the product source term and integrability of the
nonnegative norm marginal
`head ↦ ∫ tail, ‖sourceTerm (append head tail)‖`.  Product Fubini and
the measure-preserving configuration split then prove `Integrable` for the
literal canonical full-tail source term, with the particle-count cast removed
internally by the exact representative count equality.

Do not replace the norm marginal by the existing signed marginal: signed
cancellation supplies no joint norm bound.  Do not treat the result as an
arbitrary-placement theorem.  It concerns the canonical normalized subset
and placement only.  The next geometric bridge remains termwise covariance
under the root-fixed normalization permutation.  The genuinely infinite-`k`
estimates, remaining support-aware physical equalities, analytic
interchanges, and Proposition 5.12 remain open or conditional.
The integrated checkpoint passes a 9,187-job build, 531 umbrella imports, a
532-file trust audit, a 531-module/1,012-edge layer audit, 3,998
axiom-audited declarations, and 6,151 blueprint declarations.

## Arbitrary-placement full-tail normalization handoff

`Proposition512Equation538PhysicalActualErrorFullTailNormalizationTransport.lean`
is frozen at 290 lines and SHA-256
`cb9e227634b1decd1e2e0df147a977610405b51efb887d09375544238e552f72`.
It uses one direct import and exposes exactly the public structure
`Boltzmann.HardSphere.Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary`
and the theorem
`Boltzmann.HardSphere.Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary.arbitraryPlacement_fullTail_integrable_of_canonicalJointL1`;
there are no private declarations.

To use the theorem for one honest placement, supply the residual's canonical
nonroot permutation and an explicit physical permutation of the complete
tail carrier.  The latter must map the literal arbitrary subset to the
normalized subset.  Also supply the Definition-3.3 placement isomorphism,
whose inherited root law fixes the paper-root labels, the exact pointwise
tail-label law for the same ambient permutation, and literal
almost-everywhere covariance of the source term.  This is not an equivalence
chosen only from equality of finite cardinalities.

The theorem invokes the canonical joint-`L1` endpoint and then removes the
ambient relabeling through its exact measure-preserving measurable
equivalence.  It therefore concludes `Integrable` for the original
arbitrary placement.  Canonical joint `AEStronglyMeasurable` and the
nonnegative norm-marginal integrability hypothesis remain inputs.  The
subset equality, placement isomorphism, and tail-label equality are not
used by the short analytic proof itself; they intentionally retain the
physical provenance of the supplied covariance.

The residual has not been constructed from the current operator and density
interfaces.  The next substantive step is exact termwise covariance for the
actual retained operator and previous signed density, followed by a
constructor covering all honest placements.  Infinite-`k` estimates,
remaining high-level physical and analytic bridges, and Proposition 5.12
remain conditional.
The integrated checkpoint passes a 9,188-job build, 532 umbrella imports, a
533-file trust audit, a 532-module/1,013-edge layer audit, 4,000
axiom-audited declarations, and 6,153 blueprint declarations.

## All-placement actual class-first and regular supported reduction handoff

The all-placement actual-error constructor is now isolated in
`Proposition512Equation538PhysicalActualErrorAllPlacementClassFirst.lean`,
frozen at 183 lines and SHA-256
`af63474c9a7eeef9dc2f404ddc702b551fe0a6a935d045426eac9099ae4f361d`.
It has two direct imports, one public declaration, and no private
declarations.  Use
`Boltzmann.HardSphere.Definition538PhysicalPaperRootActualErrorClassFirstBoundary.of_paperRoot_canonicalJointL1_fullTailNormalization`.

For an honest placement at arbitrary ambient count `n`, set
`q = |M|ₚ - s`.  The subset proves `q ≤ n`; the theorem then performs the
dependent substitution `n = q + k`, so do not introduce a cardinal-only
carrier equivalence.  The substitution retains the exact subset, placement,
configuration, and source term.  The placement supplies class support, and
`residual.canonicalPermutation` must index both canonical joint
inputs.  Fixed-`n` obligations are already handled by the finite
`of_termIntegrable` route.

Callers must still supply `canonicalJointMeasurable`,
`canonicalNormMarginalIntegrable`, a `normalizationResidual` for every
honest placement, support-conditional `covariance`, and infinite shifted
`shiftedProductNormSummable`.  The constructor does not construct the
residual family, covariance, or infinite-`k` bound.

The supported regular reduction is in
`Proposition512Equation539PhysicalPaperRootRegularSupportedPlacementReduction.lean`,
frozen at 495 lines and SHA-256
`8031517e8c9407112f8703da5554ff0ccd71dc03cb8a4b5c0422a41c59828953`.
It has two direct imports, two public declarations, and eight private
helpers.  Construct
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary`
and apply
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary.to_supportedPlacementFullTail_eq_nonrootPhysical`.

Supply only its two local fields: `source_pointwise`, coherence of the
supported factorized source with the canonical-charted Penrose expression,
and `target_tailIntegral_interchange`, the fixed-`k`
Penrose/tail-integral commutation.  Class-first source
integrability, exact head-tail Fubini, normalized nonroot coordinates, and
volume transport are already internal to the theorem.  A retained-lift
comparison and a continuity route for integral commutation are still
missing.  Do not replace them by a cardinal equivalence, orbit constancy, or
aggregate cancellation.

The next substantive work remains construction of actual operator/density
covariance and normalization residuals, infinite-`k` norm control, the two
regular local residuals, the higher support and infinite-sum interfaces,
the remaining physical and analytic bridges, and Proposition 5.12.
The integrated checkpoint passes a 9,190-job build, 534 umbrella imports, a
535-file trust audit, a 534-module/1,017-edge layer audit, 4,003
axiom-audited declarations, and 6,156 blueprint declarations.

## Concrete Penrose interchange and integrated-source handoff

The concrete fixed-`k` target interchange is now available in
`Proposition512Equation539PhysicalRegularPenroseIntegralInterchange.lean`,
frozen at 150 lines and SHA-256
`93c27653a629c41bcd6d777c91981f4b62741724c5839b671ce4d4114cbf7b90`.
The module has three direct imports, one public declaration, and one private
helper.  Call
`Boltzmann.HardSphere.Definition510Equation529CarrierExactFactorizedRealization.integral_chartedArtificialPenroseOperator_eq_of_supportInjective`.

Supply the concrete carrier-exact factorized equation-(5.29) realization,
the molecule and normalized labeling, and precisely two provenance proofs:
`realization.truncatedFactors.multiplier M z` equals
`(realization.associated M).moleculeIndicator z` for every `z`, and the
associated prescribed flow is `supportInjectiveAtTau`.  The theorem accepts
an arbitrary parameter measure, input family, and output, and proves the
charted integral interchange.  Do not generalize this API to an arbitrary
`Module.End`; its proof uses the existing one-active-preimage theorem for the
concrete unsigned operator.  It does not invoke a hidden `L1` argument,
Fubini theorem, cardinal equivalence, or orbit-constancy premise.

Do not attempt to discharge
`Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary.source_pointwise`
from equation (5.6) and transport invariance.  Proposition 4.5(4), on locked
PDF page 35, preserves the `L1` integral.  In the proof on pages 48--49, the
paper first changes the summation order to obtain (5.38), then applies that
integral identity to the parenthesized discarded-tail expression.  The
source equality is therefore an integrated statement, not a fixed-tail
pointwise statement.  Rebuild this handoff as
placement-local `FullFlow` plus the retained lift and chart covariance, the
fixed-retained `L1` theorem and its explicit slice hypotheses, followed by
the new concrete Penrose integral interchange.

The ignored file
`tmp/ActualNormalizationResidualConstructionScratch.lean`, SHA-256
`ea7937a619390d398603679f32bd7eb8c6320e32cf997bbb1b922b09fd3155fc`
and 1,047 lines, passes strict trust-zero, warning-as-error, and permitted-
axiom checks.  It generates the physical placement transport rather than
accepting one by cardinality, proves the subset/label and previous-density
parts, and reduces actual-error normalization to
`ScratchDefinition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary.retainedOperator_conjugacy`.
The downstream scratch constructor then recovers the committed full-tail
normalization residual.  This is not yet production code.  Preserve the
single exact generated-transport conjugacy frontier; do not reintroduce the
old supplied multi-field residual or a stronger `∀ σ` covariance premise.

The integrated regular source bridge, both concrete provenance inputs, the
actual-error operator conjugacy, infinite-`k` control, remaining physical and
analytic interfaces, and Proposition 5.12 remain conditional.

With the canonical permutation fixed to the identity, the five formerly
supplied residual fields are therefore no longer the handoff: four are
generated, and the exact operator conjugacy is the sole frontier for the
fifth.

The final integrated checkpoint passes a 9,191-job build, 535 umbrella
imports, a 536-file trust audit, a 535-module/1,020-internal-edge layer audit,
4,004 axiom-audited declarations using only `Classical.choice`, `Quot.sound`,
and `propext`, 6,157 blueprint declarations, the English check on 15 files,
and the documentation-link check on 15 files and 10 local links.

## Production handoff for actual-error normalization provenance

Use
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorNormalizationResidualProvenance.lean`,
frozen at 937 lines, 47,274 bytes, and SHA-256
`e626dda3b9d5e9584e906fb1390a8c83298e53c2d9921931237eafb5a11f1c51`.
The module has two direct imports, three public declarations, and twenty
private helpers.  Its public entry points are
`Boltzmann.HardSphere.definition538PhysicalActualErrorCanonicalNormalizationTransport`,
`Boltzmann.HardSphere.Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary`,
and its method
`Boltzmann.HardSphere.Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary.toFullTailNormalizationResidualBoundary`.

For each honest placement, the transport constructs the exact
Definition-3.3 isomorphism to the canonical anchor, converts its physical
nonroot-label correspondence into a subtype equivalence, and extends that
equivalence to the complete tail carrier with `Equiv.extendSubtype`.  The
canonical permutation is definitionally `1`.  Read the `PLift` component as
the exact subset-map equality together with the pointwise physical
tail-label law; do not replace it by a cardinality statement.

Supply only the generated-transport retained-operator conjugacy through
`Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary`.
Do not strengthen this to `forall sigma`, and do not reintroduce separately
supplied subset, placement-isomorphism, label, or covariance fields.  Then
pass the still-explicit sector permutation invariance and positive/signed
compatibility to `toFullTailNormalizationResidualBoundary`; it derives the
previous signed-density pullback and returns the already committed FullTail
normalization residual.

The operator conjugacy remains a physical premise and is not recovered from
an aggregate source identity or cancellation.  Canonical joint
measurability and norm-marginal integrability remain inputs to the downstream
joint-`L1` route, while downstream class-first covariance, infinite-`k`
control, the integrated regular `FullFlow` and retained-lift comparison, and
Proposition 5.12 remain conditional.  The ignored
`tmp/ActualNormalizationResidualConstructionScratch.lean` is now superseded;
new work should use the production APIs above.

The final integrated checkpoint passes a 9,192-job build, 536 umbrella
imports, a 537-file trust audit, a 536-module/1,022-internal-edge layer audit,
4,007 axiom-audited declarations using only `Classical.choice`, `Quot.sound`,
and `propext`, 6,160 blueprint declarations, the English check on 15 files,
and the documentation-link check on 15 files and 10 local links.

## Integrated regular supported-placement production handoff

Use
`Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootRegularIntegratedSupportedPlacement.lean`,
frozen at 262 lines and SHA-256
`489f5254433fafed8a05fcee0bd86e837fa5d63dd96106a72a972a894502067c`.
It has two direct imports, one public structure, one public theorem, and one
private helper.  The entry points are
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary`
and its method
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary.to_supportedPlacementFullTail_eq_nonrootPhysical`.

For a selected supported regular placement, supply the boundary's two
concrete equation-(5.29) facts: `truncated_eq`, identifying the truncated
factor multiplier with the associated molecule indicator, and
`supportInjective`, giving injectivity of the associated flow on that
support.  Supply the third field as the exact integrated source seam.  Its
remaining proof must follow the paper order: placement-local equation-(5.6)
`FullFlow`, retained-lift and normalized-chart coherence, fixed-retained
`L1`, and the exact full-tail split with volume transport.  Do not replace
this field by a fixed-tail pointwise flow-removal assertion.

Calling `to_supportedPlacementFullTail_eq_nonrootPhysical` then invokes the
concrete factorized equation-(5.29) theorem to commute the inner fixed-`k`
tail integral.  The conclusion is the literal unweighted supported-placement
equality already used downstream.  No factorial coefficient, cardinality
surrogate, constant-orbit premise, or cancellation principle is supplied or
derived, and no off-support case is covered.

For the independent actual-error frontier, retain the ignored 156-line
`tmp/ActualRetainedOperatorComplementFiberCovarianceScratch.lean` at
SHA-256
`ec7793b3346b07b0ae7465d082f1ba55b2f123c2c1f37784b61c78b234a9f609`.
Its
`ScratchDefinition538PhysicalActualErrorComplementFiberPairConjugacyBoundary`
requires an exact complement-fiber equivalence and strict pair-operator
conjugacy; its method
`toRetainedOperatorNormalizationConjugacyBoundary` closes the retained
operator by exact `tsum` reindexing.  This scratch is not a production API.
Existing source naturality does not produce the fiber equivalence or the
cross-placement pair conjugacy, so do not present it as a proof of this seam.

The lower analytic discharge of the integrated seam, off-support regular
control, Penrose/infinite-`tsum` interchange, infinite-`k` bounds, and
Proposition 5.12 remain open.

The final integrated checkpoint passes a 9,193-job build, 537 umbrella
imports, a 538-file trust audit, a 537-module/1,024-internal-edge layer audit,
4,009 axiom-audited declarations using only `Classical.choice`, `Quot.sound`,
and `propext`, 6,162 blueprint declarations, the English check on 15 files,
and the documentation-link check on 15 files and 10 local links.
## Current handoff for the paper-ordered FullFlow/L1 route

Use the following three frozen sources.  The 349-line
`Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootRegularIntegratedFlowDecomposition.lean`
has SHA-256
`668f585d4dd21c296a4b427fdc08ac8b796df60f24e173cce6a85232e132264f`,
one direct import, one public structure, one public theorem, and one private
helper.  The 612-line
`Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootRegularIntegratedFullFlowL1Constructor.lean`
has SHA-256
`47e4efad7b1888a758054a76bb78812929293374ab29930fa26acb9ed40352be`,
three direct imports, one public structure, one public theorem, and two
private helpers.  The 120-line
`Boltzmann/HardSphere/ExactPenroseEquation529PhysicalFrozenComplementPresentation.lean`
has SHA-256
`d28f64c90d66f136c88a4871ea073faed4e0fc8176ddc84e19df15fbb37d3322`,
one direct import, one public theorem, and no private declaration.

Preserve the two decomposition fields in their paper order.  First prove
(A) `sourceIntegral_eq_iteratedChartedComplementFlow`: the exact source
integral becomes the iterated charted Penrose expression whose input still
contains the complementary flow.  Then prove
(B) `complementFlowTailIntegral_eq_unflowed`: for every retained
configuration, Proposition 4.5(4) removes that flow at the tail-integral
level.  Do not replace (B) by pointwise flow removal.  The public
`toIntegratedSupportedPlacementBoundary` theorem performs the concrete
equation-(5.29) integral commutation before and after (B).

The lower FullFlow/L1 boundary deliberately has fourteen fields:
`truncated_eq`, `supportInjective`, `fullFlow`, `ambient`, `fullTailChart`,
`fullTailChart_measurePreserving`, `source_coordinate`, `retainedLift`,
`tailChart`, `tailChart_measurePreserving`, `retainedChart`,
`merge_eq_ambient`, `slice_integrable`, and `density_coherence`.  Supply
these literal fields; do not compress the coordinate square, measure
preservation, or slice integrability into an untracked analytic assertion.
The constructor uses class-first source integrability for genuine product
Fubini and builds (A) and (B) in that order.

The frozen-complement API
`Definition510Equation529RetainedBoundary.toBoundedCarrierExactPresentationAt_artificialPenroseOperator_eq_ambient_frozenComplement`
already handles every ambient `f` and `z0`.  Its left side is the bounded
retained presentation acting on the restriction of `f` to the fiber with
the complement of `z0`, evaluated at the normalized retained chart of
`z0`; its right side is that same retained boundary's ambient artificial
Penrose operator at `z0`.  This exact local-to-ambient orientation is useful
for `retainedLift`, but it does not identify either endpoint with the two
operator families appearing in that field.

The handoff therefore has two strict operator seams.  (a) Prove the
arbitrary-input, arbitrary-point equality from `classFirst.penroseBlock` to
the selected retained boundary's ambient artificial Penrose operator.  (b)
Identify the selected boundary's bounded presentation with the global
`realization.toPresentation` component in the target molecule and physical
normalized chart, including component transport, both multipliers, carrier
identity, and the frozen-fiber ambient/merge coordinates.  Equation (5.15)
cannot manufacture these identifications.

Keep the scope explicit: the result covers one supported regular placement
at fixed `k`.  Off-support control, Penrose/infinite-`tsum` interchange,
infinite-`k` control, and Proposition 5.12 remain open.

## Final integrated verification checkpoint

The final integrated checkpoint passes a 9,196-job build, 540 umbrella
imports, a 541-file trust audit, a 540-module/1,028-internal-edge layer audit,
4,014 axiom-audited declarations using only `Classical.choice`, `Quot.sound`,
and `propext`, 6,167 blueprint declarations, the English check on 15 files,
and the documentation-link check on 15 files and 10 local links.

The unstaged verification run passed gates 1 through 9.  Gate 10 failed only
because the expected generated umbrella and blueprint changes were not yet
staged; this is a staging-state failure, not a failure of the preceding
build or audits.  The final staged verification remains to be run.

The subsequent staged verification passed all ten gates with the same
integrated metrics above.

## Handoff for the integrated support bridge and equation-(5.39) consumer

Use
`Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootIntegratedFullFlowL1SupportBridge.lean`,
frozen at 177 lines and SHA-256
`35c681e467082967f96be21308079ab24d7e38a9e5a123308137ab26e5f2df80`.
It has two direct imports and two public endpoints.

For a support bridge, call
`Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary.of_integratedFullFlowL1_canonicalNormalization_finiteClasses`.
Supply a
`Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary`
for each supported class, tail size, and source permutation.  The endpoint
converts each boundary to the supported-placement equality and automatically
reuses the canonical normalization transport and finite flattened-orbit
summability already proved by the provenance constructor.  Keep the three
support-side residuals literal: off-support zero, classwise Penrose/`tsum`
compatibility, and permutationwise integral/`tsum` compatibility.

For the direct paper-root conclusion, call
`definition512Equation539PhysicalOrbitAssemblyBoundary_of_integratedFullFlowL1_paperRootClassFirst`.
It constructs the same regular bridge internally and passes it, together
with the existing `actualClassFirst` boundary and implicit actual assembly,
to the literal equation-(5.39) physical orbit-assembly consumer.  Do not add
a coverage premise, cardinality-selected transport, orbit constancy,
cancellation, or pointwise flow-removal hypothesis; none is used here.

Retain two ignored obstruction witnesses.  Seam (a) is recorded by the
190-line `tmp/PenroseBlockRetainedBoundarySeamScratch.lean`, SHA-256
`3f810a92d6b0fa54eb7d25e1bb005ff3e3a1346c037a01f8a5ac4eb28ed6b1ab`:
the missing datum is the arbitrary-input, arbitrary-point identity from the
class-first block to one concrete ambient retained equation-(5.29) operator.
Seam (b) is recorded by the 66-line
`tmp/LocalGlobalPresentationSeamScratch.lean`, SHA-256
`111705e42190bc906fa09c7abd4fd460742d562786c552bf63480108fddc7ddd`:
the local/global operator identity follows from three exact component laws
for transport and the two multipliers, but those laws are not currently
derived.  Both files remain ignored and must not be cited as production
theorems.

## Final integrated verification checkpoint

The integrated checkpoint passes a 9,197-job build, 541 umbrella imports, a
542-file trust audit, a 541-module/1,030-internal-edge layer audit, 4,016
axiom-audited declarations using only `Classical.choice`, `Quot.sound`, and
`propext`, 6,169 blueprint declarations, the English check on 15 files, and
the documentation-link check on 15 files and 10 local links.

Verification gates 1 through 9 passed.  Gate 10 reported only the expected
diff because the integrated generated files had not yet been staged.  Run
the final staged verification after staging the exact checkpoint paths.

### Staged verification closure

On the exact nine-path staged index, `scripts/verify.sh` passed all ten gates
with exit code 0 and the same counts recorded above.  Gate 10's cleanliness
check passed.  This result supersedes the staged-rerun instruction above.

## Handoff: concrete Penrose transport and integral majorant

Treat the following three production freezes as one deliberate interface
update.

1. `Proposition512Equation539PhysicalRegularConcretePenroseTsum.lean` is
   frozen at 259 lines and SHA-256
   `c574f0209f9e309df8f2c25c9bf7258302c106865b11d707cdedb85425017ebe`.
   It has two direct imports, one public theorem, and three private helpers;
   strict compilation and the 8,846-job target build pass.  Call
   `Definition510Equation529CarrierExactFactorizedRealization.definition539RegularPostL1OrbitPenroseTsumCompatibility_of_finiteFiber`
   for the concrete equation-(5.29) regular Penrose/`tsum` boundary.  The
   proof tests legacy universal `rawSummable` on constant `1`, obtains finite
   complete flow fibers, and transports the genuine pointwise `HasSum`
   through a finite sum.  Do not generalize this to continuity of arbitrary
   `Module.End`; it uses no `supportInjective`, `truncated_eq`, or positivity.
2. `Proposition512Equation538IntegralTsumMajorant.lean` is frozen at 62 lines
   and SHA-256
   `139cae9eb5631f7f68daad780fefbc4b0e98b7192aa15c116d82cfdc6daead7b`.
   It has one direct import and one public theorem.  Use
   `Definition538IntegralTsumBoundary.of_norm_le` only after providing a
   genuine `L1` majorant boundary, almost-everywhere strong measurability of
   each target term, and almost-everywhere norm domination.  The theorem
   transfers the boundary; it does not itself exchange integral and `tsum`.
3. The 176-line, three-import
   `Proposition512Equation539PhysicalPaperRootIntegratedFullFlowL1SupportBridge.lean`,
   SHA-256
   `0302e163c31b977d112c0e21f1dd90ef081a4a6650163dec5fcd297815ffa442`,
   supersedes its 177-line SHA-256
   `35c681e467082967f96be21308079ab24d7e38a9e5a123308137ab26e5f2df80`
   freeze.  Its two public names are unchanged.  Both signatures remove the
   explicit `penrose_tsum` binder and construct that proof internally from
   item 1; all other binders and both conclusions remain literal.

Continue on either of the two remaining regular obligations.  For
permutationwise infinite-`k` `integralTsumBoundary`, item 2 is the approved
reduction, but the concrete majorant, target measurability, and domination
are not yet constructed.  For off-support zero, preserve the ignored strict
obstruction witness `tmp/RegularOffSupportTargetZeroScratch.lean`, frozen at
148 lines and SHA-256
`395b94e2bfbf74470a53d0d85a8e0bf2f1c6ac195ef9fd6eb653030ace6be90d`.
Its weakest missing statement is `TargetKTerm != 0 -> realized source
support`; available data prove neither total coverage nor a termwise result
from aggregate cancellation.

Keep the physical local/global presentation seams, infinite-`k` analysis,
actual-error assembly and `actualClassFirst` inputs, and the final
Proposition 5.12 closure visible.  On paper pages 48--49, (5.37) is reordered
into (5.38), and Proposition 4.5(4), with (1.11), is used only after tail
integration to obtain (5.39).  Do not replace that order with pointwise
flow removal or orbit constancy.

## Integrated verification status for handoff

The unstaged `scripts/verify.sh` run passes gates 1 through 9.  Its exact
counts are 9,199 build jobs, 543 umbrella modules, 544 trust-audited files,
543 import-DAG modules with 1,034 internal edges, 4,018 axiom-audited
declarations using only `Classical.choice`, `Quot.sound`, and `propext`, and
6,171 blueprint declarations.  The English check passes on 15 files, and the
documentation-link check passes on 15 files and 10 local links.  Gate 10
shows only the expected generated/dependency diff in the pre-staging tree;
run the final staged verification after the exact checkpoint paths are
staged.

### Staged verification closure for this update

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  The unchanged metrics are 9,199 jobs, 543 umbrella
modules, 544 trust files, a 543-module/1,034-internal-edge import DAG, 4,018
permitted-only axiom declarations, 6,171 blueprint declarations, English 15,
and links 15 files/10 local.  Gate 10 cleanliness passes, superseding the
earlier pre-staging pending instruction.

## Handoff after concrete regular majorant and automatic shifted summability

Three production modules are now frozen.

1. `Proposition512Equation539PhysicalPaperRootIntegratedFullFlowL1MajorantSupportBridge.lean`
   is frozen at 111 lines and SHA-256
   `ac8964057ab7031e55e2ff5caa3a75714b9d479fb417877d6a42387eb8dbc774`.
   It has two imports, one public declaration, and no private declarations.
   Its exact majorant dependency is class, permutation, `k`, then non-root
   point.  Supply a genuine majorant `Definition538IntegralTsumBoundary`,
   target `AEStronglyMeasurable` for every `k`, and almost-everywhere norm
   domination to obtain the existing integrated support bridge.  Keep
   off-support target zero supplied separately.  There is intentionally no
   duplicate direct equation-(5.39) wrapper.
2. `Proposition512Equation539PhysicalRegularConcreteNormMajorant.lean` is
   frozen at 316 lines and SHA-256
   `5d35b8ee221f63eabfdffd379ad12d2e0398edd6f21ec73b3a1b32f9bf174fd5`.
   It has two imports, two public declarations, and four private
   declarations.  Under exact `truncated_eq`, the finite equation-(5.29) flow
   fiber gives pointwise target-norm domination by the charted weighted
   unsigned majorant.  Preserve the factor `|AL'(F)|`: there is no available
   `|AL'(F)| <= 1` theorem.  Do not read this result as a measurability or
   infinite-`k` `L1` statement.
3. `Proposition512Equation538PhysicalActualErrorAutomaticShiftedSummabilityClassFirst.lean`
   is frozen at 391 lines and SHA-256
   `3a57e6bd48da521a7204c36a5b17eea76dd500aaa530b56125c6615a57547cd4`.
   It has three imports, one public declaration, and three private helpers.
   Its public constructor is the exact prior all-placement class-first
   constructor minus only `shiftedProductNormSummable`.  The derivation is
   noncircular: canonical joint `L1` data lead through the normalization
   residual and source-coherent Fubini identity to
   `assembly.nonroot_integral_tsum`, followed by finite permutation and
   finite Definition-5.11 error-class summation.

Their strict checks and target builds pass at 9,039, 8,846, and 8,986 jobs,
respectively, and import-only audits use only `Classical.choice`,
`Quot.sound`, and `propext`.

The next regular task is to prove `AEStronglyMeasurable` for the charted
weighted majorant and then its permutationwise infinite-`k`
`Definition538IntegralTsumBoundary`; the support implication needed for
off-realized-support target zero remains independent and open.  The actual
route no longer needs a supplied shifted-product summability proof, but it
still needs canonical joint measurability and norm-marginal integrability,
the normalization-operator conjugacy and covariance data, and the remaining
literal constructor inputs.  Preserve the paper's pages-48--49 order:
(5.37) is reordered into (5.38), and Proposition 4.5(4), with (1.11), is
used only after tail integration toward (5.39).  Never substitute pointwise
flow removal or orbit constancy.  Physical local/global seams and
Proposition 5.12 are still outside this increment.

## Integrated verification status for this handoff

The unstaged `scripts/verify.sh` run passes gates 1 through 9.  Its exact
counts are 9,202 build jobs, 546 umbrella modules, 547 trust-audited files, a
546-module/1,041-internal-edge import DAG, 4,022 axiom-audited declarations
using only `Classical.choice`, `Quot.sound`, and `propext`, and 6,175
blueprint declarations.  The English check passes on 15 files; the
documentation-link check passes on 15 files and 10 local links.  Gate 10
shows the expected generated/dependency diff before staging, so the exact
staged rerun remains the closure step.  Keep the corrected two-public and
four-private concrete norm-majorant surface recorded above.

### Staged verification closure for this handoff

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  The unchanged metrics are 9,202 jobs, 546 umbrella
modules, 547 trust files, a 546-module/1,041-internal-edge import DAG, 4,022
permitted-only axiom declarations, 6,175 blueprint declarations, English 15,
and links 15 files/10 local.  Gate 10 cleanliness passes and supersedes the
pre-staging pending instruction.  Retain the two-public/four-private concrete
norm-majorant record.

## Current handoff: three premise reductions after the concrete norm majorant

The following production modules are frozen for the next owner.

1. `Proposition512Equation539PhysicalRegularConcreteMajorantMeasurability.lean`
   is 168 lines, SHA-256
   `db27aee0ca2e8078533f00a55631362d3149f2b8ed1874f3553231f66cc89d6a`,
   with one direct import, one public theorem, and two private lemmas.  It
   pulls genuine measurability of the literal canonical signed Penrose output
   through the measurable chart and fixed-root assembly to obtain the exact
   tail summand's `AEStronglyMeasurable`.  It does not prove the full output
   measurable.  Do not replace its `Measurable` premise by an ambient
   almost-everywhere statement: a full-volume null set need not restrict to a
   null set on the fixed-root slice.
2. `Proposition512Equation539PhysicalRegularConcreteMajorantIntegralTsum.lean`
   is 86 lines, SHA-256
   `4142f125a764d40e67f2176af15a6ffc6d03251eb2e6658a56723e128d9b3fb7`,
   with two direct imports, one public theorem, and no private declarations.
   It combines a supplied weighted-majorant
   `Definition538IntegralTsumBoundary`, supplied target measurability, exact
   `truncated_eq`, and the frozen pointwise norm estimate to construct the
   signed target boundary.  It does not construct either analytic premise or
   turn signed pointwise summability into a sum of integrated norms.
3. `Proposition512Equation538PhysicalActualErrorOperatorConjugacyClassFirst.lean`
   is 153 lines, SHA-256
   `d2c2888c8b517e80810c0997e241f41874b5294ecaffb605c55d3c0e93627366`,
   with two direct imports, one public theorem, and no private declarations.
   It deletes only the separate normalization-residual binder.  The generated
   placement transport fixes the canonical permutation to the identity, and
   retained-operator conjugacy plus preceding-sector invariance and the
   positive/signed bridge produce the residual.  The operator conjugacy,
   joint `L1` inputs, and subset covariance remain premises.

Owner verification is complete: strict trust-zero, warnings-as-errors, and
`autoImplicit = false` checks pass without diagnostics; target builds pass
at 8,847, 8,848, and 8,989 jobs, respectively.  Import-only axiom checks
report exactly `Classical.choice`, `Quot.sound`, and `propext`; public theorem
prints expose no private names, and forbidden-token and whitespace scans are
clean.  These are per-owner module gates only; no final integrated metrics
are recorded at this checkpoint.

The next regular work is to construct the weighted unsigned majorant's
permutationwise infinite-`k` boundary, establish genuine measurability of the
full literal signed Penrose output, and prove the independent off-support
target-to-source implication.  The actual route needs support-based placement
coverage for every admissible subset before covariance can be derived: the
present generated transport quantifies only over placements that already
exist.  Canonical joint measurability, canonical norm-marginal integrability,
the retained-operator conjugacy seam, aggregate covariance, and the final
Proposition 5.12 consumer remain open.

Keep the locked-paper order exact.  Proposition 4.5(4) on page 35 preserves
an integral.  Pages 48--49 first reorder (5.37) to (5.38) and integrate the
tail variables, then use Proposition 4.5(4) together with (1.11) toward
(5.39).  No pointwise complementary-flow removal or orbit constancy is
available.

## Integrated verification checkpoint for this handoff

The unstaged `scripts/verify.sh` run passes gates 1 through 9 with 9,205
build jobs, 549 umbrella modules, 550 trust files, a 549-module/1,046-
internal-edge import DAG, 4,025 permitted-only axiom declarations, and 6,178
blueprint declarations.  The English check passes on 15 files, and the
documentation-link check passes on 15 files and 10 local links.  Gate 10
reports the expected generated/dependency diff before staging; an exact
staged cleanliness rerun remains pending.

### Staged verification closure for this handoff

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  Metrics are unchanged: 9,205 build jobs, 549 umbrella
modules, 550 trust files, a 549-module/1,046-internal-edge import DAG, 4,025
permitted-only axiom declarations, 6,178 blueprint declarations, English 15,
and links 15 files/10 local.  Gate 10 cleanliness passes and supersedes the
pre-staging pending note above.

## Current handoff: placement coverage and identity-canonical full-tail L1

Two owner-frozen modules are ready for the next integration checkpoint.

1. `Proposition512Equation538PhysicalActualErrorTailPlacementCoverage.lean`
   is 374 lines, SHA-256
   `e299c78967f8dd984a5b71b3bb8d187d6ef0896a7ddb9401b61d2b1d5f48e07e`,
   with two imports, two public declarations, and five private lemmas.  From
   physical support, the exact nonroot-count bound, and an admissible tail
   subset, it constructs a literal strict-retained placement anchor and a
   witness that the fiber is nonempty.  The relabeled molecule is carried by
   `Definition510Equation517PhysicalRetainedRepresentative`, so the
   Definition-3.3 retained bridge is explicit, the Definition-5.11 quotient
   class is unchanged, and the nonroot subset is exactly the requested one.
   The selected finite subset equivalence is noncanonical and is used only
   for this explicit representative existence; it proves no operator,
   density, source, integral, orbit, or covariance statement.
2. `Proposition512Equation538PhysicalActualErrorIdentityCanonicalFullTailL1ClassFirst.lean`
   is 319 lines, SHA-256
   `34968f7028625a1fe43b22d91b3d6ede07a69106d25880a3633ebbb6b54c9e6b`,
   with one import, one public theorem, and one private lemma.  It replaces
   per-canonical-permutation joint measurability and norm-marginal `L1` by
   full-tail `Integrable` at the single identity canonical placement for each
   class, support witness, and `k`.  The exact normalization residual has
   canonical permutation `1`; retained-operator conjugacy transports that
   input to arbitrary canonical placements, after which the
   measure-preserving head-tail equivalence reconstructs the joint
   `AEStronglyMeasurable` and norm-marginal `Integrable` fields.

The second module does not prove the identity-canonical full-tail `L1`
premise.  Paper-root assembly provides fixed-head slices only, the nonroot
integral-`tsum` statement concerns norms of signed marginals rather than an
iterated pointwise norm, source-coherent Fubini consumes rather than creates
full-tail integrability, and a broad-reindexing derivation would be circular.
It also retains operator conjugacy, sector invariance, positive/signed
compatibility, and support-conditional subset covariance.

Owner-local validation passes: coverage passes strict trust-zero,
warnings-as-errors, and `autoImplicit = false`, an 8,949/8,949 target build,
and its permitted-axiom audit.  Identity full-tail `L1` passes the same
strict gate, an 8,990/8,990 target build, an independent static semantic
audit, and an import-only axiom surface of exactly `Classical.choice`,
`Quot.sound`, and `propext`.  These are frozen owner gates, not final project
metrics.

Keep the ignored measurability result as a blocker rather than a theorem-
library claim: `tmp/ConcreteFiberSumMeasurabilityScratch.lean` is 132 lines,
SHA-256
`28c6ed7bcea4d8611cb5750736cd6121e0910e8b1f0c3b56c000f307c73b6982`.
It proves measurability from a supplied countable measurable finite-branch
realization, but current modified-flow, allowed-factor, and associated-
indicator APIs do not provide that realization.  Its initial-set example
proves the associated indicator can be nonmeasurable; ambient almost-
everywhere data still cannot be pulled to a fixed-root slice.

The next owner should use supported placement existence only as the carrier
for a separately proved support-conditional covariance theorem.  The exact
frontier remains operator/source/density covariance, retained-operator
conjugacy, identity-canonical full-tail `L1`, full signed-output
measurability, the weighted-majorant infinite-`k` and off-support boundaries,
the remaining physical seams, and Proposition 5.12.  No final metrics are
recorded here.

## Addendum: covariance is no longer an independent class-first input

The 503-line, 24,844-byte
`Proposition512Equation538PhysicalActualErrorIdentityCanonicalFullTailL1SubsetCovarianceClassFirst.lean`,
SHA-256
`da129743deca0f35797288e42c44e1ad4d162daa25bc2bbb78010efbf65b8e4b`,
is frozen with two imports, two public theorems, and three private lemmas.
Coverage supplies an honest placement over each supported admissible subset;
identity-canonical full-tail `L1` and retained-operator conjugacy identify
every placement integral with one canonical signed integral; and faithful
factorial-orbit collapse proves support-conditional subset covariance.  With
the existing assembly, the companion endpoint constructs the class-first
boundary without accepting covariance as a separate argument.

Do not read this as covariance generated by the noncanonical finite subset
equivalence, aggregate-to-termwise reasoning, positivity, or cancellation.
Identity full-tail `L1`, operator conjugacy, sector invariance,
positive/signed compatibility, and class-first assembly remain explicit.
The ignored 132-line measurability blocker at SHA-256
`28c6ed7bcea4d8611cb5750736cd6121e0910e8b1f0c3b56c000f307c73b6982`
is unchanged, and full Proposition 5.12 closure remains beyond this handoff.

Strict checks, the 8,992/8,992 target build, the axiom audits for both public
theorems, each restricted to `Classical.choice`, `Quot.sound`, and `propext`,
and the independent semantic audit pass.  These are owner-local freeze gates;
no final integrated metrics are recorded.

## Integrated verification checkpoint for this handoff

The unstaged `scripts/verify.sh` run passes gates 1 through 9 with 9,208
build jobs, 552 umbrella modules, 553 trust files, a 552-module/1,051-
internal-edge import DAG, 4,030 axiom-audited declarations restricted to
`Classical.choice`, `Quot.sound`, and `propext`, and 6,183 blueprint
declarations.  English passes on 15 files, and documentation links pass on 15
files and 10 local links.  Gate 9 explicitly skips because `Examples` is
absent.  Gate 10 records the expected pre-staging generated/dependency diff,
so exact staged cleanliness remains pending.

### Staged handoff closure and coverage freeze correction

The coverage EOF-hygiene correction changes the authoritative freeze of
`Proposition512Equation538PhysicalActualErrorTailPlacementCoverage.lean` to
374 lines and 17,188 bytes, SHA-256
`e299c78967f8dd984a5b71b3bb8d187d6ef0896a7ddb9401b61d2b1d5f48e07e`.
This supersedes all earlier 375-line/
`ad4620bae8d263231425349ca2305bec43afd126c356b653fd443e183e176ce0`
handoff records.

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  The unchanged metrics are 9,208 jobs, 552 umbrella
modules, 553 trust files, a 552-module/1,051-internal-edge import DAG, 4,030
permitted-only axiom declarations, 6,183 blueprint declarations, English 15,
and links 15 files/10 local.  Gate 9 explicitly skips because `Examples` is
absent, and gate 10 is clean.  This result supersedes the pending staged-
cleanliness note above.

## First-layer class-first handoff and two exact remaining seams

Use
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorFirstLayerClassFirst.lean`
as the first-layer endpoint.  It is frozen at 110 lines and 5,121 bytes,
SHA-256
`be3961bd1b0a1dc1aa48aef3ad4530d9a55f4704dcc8f2246a0ea0421dc843e9`,
with one direct import, one public theorem, and no private declaration.  The
input `i.1 = 0` (`i.val = 0`) invokes the initial-density theorem and removes
only the explicit previous-sector permutation-invariance argument.  Continue
to supply identity-canonical full-tail `L1`, retained-operator normalization
conjugacy, and positive/signed compatibility exactly as stated.

Do not attempt to manufacture identity full-tail `L1` from the current
paper-root assembly.  The ignored 123-line
`tmp/PhysicalActualErrorIdentityCanonicalFullTailL1Audit.lean`, SHA-256
`371e4d3820b0cd2b69f1290756f0cc0b6424e17a65dbab506db981e01fd10a58`,
shows the strongest valid result is fixed-head tail integrability.  The
signed `nonroot_integral_tsum` boundary controls
`head ↦ ‖∫ tail, source‖`, not `head ↦ ∫ tail, ‖source‖`, and the broad
Tonelli adapter adds no joint measurability or head-direction `L1` data.
Using downstream class-first integration to recover this input would be
circular.

Keep the operator task separate.  The ignored 156-line
`tmp/ActualRetainedOperatorComplementFiberCovarianceScratch.lean`, SHA-256
`ec7793b3346b07b0ae7465d082f1ba55b2f123c2c1f37784b61c78b234a9f609`,
requires an exact equivalence between the two genuine discarded-complement
fibers and conjugacy of every corresponding strict physical error-pair
operator.  Its `toRetainedOperatorNormalizationConjugacyBoundary` method
then uses exact `tsum` reindexing.  Existing equation-(5.17) source
naturality proves neither lower premise.

The first-layer owner run passes strict validation, the 8,993/8,993 target
build, the allowed-axiom audit with only `Classical.choice`, `Quot.sound`,
and `propext`, and an independent semantic audit.  Follow the locked paper
pages-48--49 sequence: exact tail reordering and genuine integration first;
Proposition 4.5(4) removes complementary flow only from the integrated `L1`
expression; equation (1.11) is applied afterward to the factorial tail
series.  Do not use pointwise flow removal, signed cancellation, or orbit
constancy.  These are handoff gates, not final integrated metrics.

### Exact staged-index handoff closure

The exact nine-path staged index passes all ten `scripts/verify.sh` gates
with exit code 0.  Final integrated metrics are 9,209 jobs, 553 umbrella
modules, 554 trust files, a 553-module/1,052-internal-edge import DAG, 4,031
audited declarations restricted to `Classical.choice`, `Quot.sound`, and
`propext`, and 6,184 blueprint declarations.  English passes on 15 files;
documentation links pass on 15 files and 10 local links.  Gate 9 explicitly
skips because `Examples` is absent, and gate 10 is clean.  Treat this as the
authoritative closure of the exact staged index.

## Current provenance and class-first handoff checkpoint

Use the following three frozen modules as the current theorem-facing entry
points.

1. `Proposition512Equation48PositiveSignedCompatibilityProvenance.lean` is
   182 lines/8,043 bytes, SHA-256
   `771903464260548d465b98879fdc46b19ef6222d0a91729b74ab65cec7d12414`,
   with one import, one public theorem, and four private mechanics.  The
   8,697/8,697 target and allowed-axiom audit pass.  Call
   `definition48GrandCanonicalPositiveSignedCompatibility_of_data`; do not
   request a separate compatibility witness.  It covers every particle
   sector, truncated layer, and required extended iterate from concrete
   Definition-4.8 data.
2. `Proposition512Equation538PhysicalActualErrorFullProductMajorantIntegrability.lean`
   is 218 lines/10,661 bytes, SHA-256
   `1fea35406667f535ef8014b6842dbd416d37c82cbda78635785b025536e4b724`,
   with one import, three public theorems, and no private declaration.  Use
   `identityCanonicalFullTail_integrable_of_fullProductMajorant` once the
   literal source is `AEStronglyMeasurable` and the exact unsigned
   full-product majorant is integrable.  At a supported paper-root source,
   `paperRootSupportedActualError_integrable_of_fullProductMajorant` obtains
   `O1` domination from the stored boundary.  These theorems do not construct
   source measurability or majorant `L1`.
3. `Proposition512Equation538PhysicalActualErrorPermutationEquivariantClassFirst.lean`
   is 184 lines/9,140 bytes, SHA-256
   `3f50ea078526b79eb17d2c699e58cfb853a129987b07ede05c456c8b214807e2`,
   with three imports, two public theorems, and no private declaration.  Its
   8,995/8,995 target and allowed-axiom audit pass.  For a general layer use
   the permutation-equivariant endpoint; for `i.1 = 0` use the first-layer
   endpoint.  Both generate positive/signed compatibility, and the latter
   also needs no global dynamics-equivariance input.  Continue to provide
   identity-canonical full-tail `L1` and retained-operator conjugacy.

The next analytic task is not to reuse fixed-head slices or the signed
integrated marginal.  It is to prove literal product-space source
`AEStronglyMeasurable` and integrability of the displayed unsigned majorant,
without extracting either fact from downstream class-first integration.
The independent operator task remains an explicit discarded-complement-
fiber equivalence plus strict error-pair conjugacy; current source naturality
does not produce these data.

Maintain the locked pages-48--49 sequence: exact tail reordering and genuine
integration first, Proposition 4.5(4) only for integrated complementary-flow
`L1` removal, and equation (1.11) afterward for the factorial tail series.
Do not use pointwise flow removal, signed cancellation, or aggregate-to-
termwise reasoning.  This handoff note records source freezes only and does
not claim final integrated metrics or completion of Proposition 5.12.

### Full-product majorant final-byte correction

The authoritative handoff freeze for
`Proposition512Equation538PhysicalActualErrorFullProductMajorantIntegrability.lean`
is 219 lines and 10,752 bytes, SHA-256
`691bf853efc847912bafa4c7a2d3998855c661dcb9a4857a6744536d4ab9c4e3`,
with two direct imports, three public theorems, and no private declaration.
The exact owner import
`ExactPenrosePhysicalEquation517PaperRootSupportedFactorization` has been
restored.  Root strict validation passes, the 8,953/8,953 target passes, and
the axiom audit contains only `Classical.choice`, `Quot.sound`, and `propext`.
This supersedes the earlier `1fea35406667f535ef8014b6842dbd416d37c82cbda78635785b025536e4b724`,
218-line, 10,661-byte, one-import handoff entry above.  Continue to use the
same exact reduction and nonclaims.  This correction asserts no integrated
metrics.

### Exact 11-path staged-index integrated closure

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  The final integrated counts are 9,212 build jobs, 556
umbrella modules, 557 trust-audited files, a 556-module/1,058-internal-edge
import DAG, 4,037 audited declarations depending only on
`Classical.choice`, `Quot.sound`, and `propext`, and 6,190 blueprint
declarations.  The English check passes on 15 files and the documentation-
link check passes on 15 files and 10 local links.  Gate 9 explicitly skips
because `Examples` is absent, and gate 10 is clean.

For this closure, the authoritative full-product-majorant handoff freeze is
SHA-256
`691bf853efc847912bafa4c7a2d3998855c661dcb9a4857a6744536d4ab9c4e3`,
219 lines, 10,752 bytes, and two direct imports.  This is the final integrated
handoff closure of the exact 11-path staged index.

## Automatic compatibility and identity-majorant handoff

Use these authoritative final-byte entry points.

1. `Proposition512Equation538PhysicalActualErrorPaperRootPostL1AutomaticPositiveSigned.lean`
   is frozen at 83 lines and 3,704 bytes, SHA-256
   `9150a99b4c09a6cb025976f6bc98f4050359a3ffad998378845b6ac48119e54e`,
   with two imports, two public theorems, and no private declaration.  Use
   `toActualErrorPostL1ConstructorBoundary_automaticPositiveSigned` or
   `toActualErrorPostL1Boundary_automaticPositiveSigned`; do not request a
   separate compatibility witness.  Continue to supply the same
   real-correlation and Tonelli assembly data, and the same decomposition and
   analytic boundaries at the coarse endpoint.
2. `Proposition512Equation539PhysicalPaperRootAutomaticPositiveSignedStrictClosure.lean`
   is frozen at 67 lines and 3,291 bytes, SHA-256
   `d2024b8261867fb562684c74126a070da0ed5b18e921ddc6088afa477f3739d6`,
   with two imports, one public theorem, and no private declaration.  Use
   `definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges_finiteUpperClass_of_data`
   once the exact regular bridge, actual bridge, and upper integrability
   family exist.  It removes compatibility only; it does not construct any
   of those three inputs.
3. `Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorant.lean`
   is frozen at 519 lines and 24,790 bytes, SHA-256
   `22e866f1660ad4dffebd4f9c011f5335b547394f31cac5d7863c39b4c12491c3`,
   with two imports, three public declarations, and eleven private mechanics.
   Use its named identity-canonical supported majorant and automatic `O1`
   theorem.  The final endpoint closes the fixed-class, fixed-support,
   fixed-`k` full-tail `Integrable` goal once the literal source is
   `AEStronglyMeasurable` and the displayed majorant pullback is `Integrable`
   on the exact tail carrier with `volume`.

The source freezes pass strict checks and target builds at 8,945/8,945,
9,018/9,018, and 8,965/8,965 jobs.  Import-only declaration/axiom probes,
the guarded majorant private-name probe, import and forbidden-token checks,
and independent frozen-byte semantic audits pass.  The only audited axioms
are `Classical.choice`, `Quot.sound`, and `propext`.  Root integrated metrics
are intentionally pending.

The next analytic task is exactly the literal source
`AEStronglyMeasurable` proof and the full-product `L1` proof for the named
majorant.  Do not infer either from fixed-head slices or the signed integrated
marginal.  In parallel, the retained actual-error normalization task still
needs the genuine discarded-complement-fiber equivalence and strict
error-pair operator conjugacy; the new majorant does not solve that molecular
seam.

Keep the regular route separate.  Its strict bridge still retains
permutationwise integral--series control and the off-support target-zero
implication.  Do not derive the latter from an aggregate equality, which may
hide cancellation.  Complete those regular residuals and the remaining
actual/physical analytic inputs before invoking the strict closure or the
existing Proposition-5.12 consumer.

Follow the locked pages-48--49 sequence: exact tail reordering and genuine
integration yield equation (5.38); Proposition 4.5(4) removes complementary
flow only from the integrated `L1` expression; equation (1.11) is applied
only afterward to the factorial tail series toward equation (5.39).  Do not
introduce pointwise flow removal, orbit constancy, signed cancellation, or
aggregate-to-termwise reasoning.  This handoff records source progress only;
Proposition 5.12 and final integrated verification remain open.

### Exact 11-path staged-index handoff closure

On the exact 11-path staged index, `scripts/verify.sh` passes gates 1 through
10 with exit code 0.  The authoritative integrated handoff metrics are 9,215
build jobs, 559 umbrella modules, 560 trust-audited files, a 559-module/
1,064-internal-edge import DAG, 4,043 axiom-audited declarations depending
only on `Classical.choice`, `Quot.sound`, and `propext`, and 6,196 blueprint
declarations.  English passes on 15 files, and documentation links pass on 15
files and 10 local links.  Gate 9 records the expected skip because
`Examples` is absent, and gate 10 is clean.  This final integrated handoff
closure supersedes the pending verification qualification immediately above;
the remaining Proposition-5.12 mathematical obligations stay open.

### Handoff: paper-root majorant joint `L1` and public carrier API

Resume from these two production freezes:

1. `Proposition512Equation538PhysicalActualErrorPaperRootMajorantJointIntegrability.lean`
   is 451 lines/21,593 bytes, SHA-256
   `f4d647e66e0e258237b9c2f2bb493700e9019b05580cb0f414d587142d5edaa5`,
   with two imports, three public theorems, and two private sigma-finiteness
   instances.  Use its zero-extended theorem for the minimal normalized-tail
   route, its supported theorem on `assembly.realizedSupport`, and its sector
   theorem when the primitive equation-(5.32) upper-integrability family is
   available.  The last route bounds one fixed factorial term by the exact
   nonnegative `HasSum`; it does not use signed cancellation.
2. `Proposition512Equation538PhysicalActualErrorPaperRootMajorantClassFirst.lean`
   is 239 lines/11,759 bytes, SHA-256
   `bf236d596caaa7853f3ed31ddf622865295645a6d7de0df98aca0908b015cdd7`,
   with two imports, two public theorems, and no private declaration.  Use the
   general endpoint with truncated-dynamics permutation equivariance or the
   first-layer endpoint with `i.1 = 0`.  Both still require the classwise
   literal source `AEStronglyMeasurable`, exact identity-canonical paper-root
   majorant `Integrable`, and retained-operator conjugacy families.

Owner strict checks, target builds, import-only declaration/axiom probes,
import and private-surface checks, and independent semantic audits pass.  The
only axioms are `Classical.choice`, `Quot.sound`, and `propext`.  Do not quote
integrated counts until the root verifies the exact staged index.

Treat joint product-space `AEStronglyMeasurable` as the minimal remaining
analytic seam.  Do not infer it from all fixed-head slices or from an
integrable equation-(5.32) upper sum; neither implication is valid.  The
next analytic bridge should transport the proved paper-root product
majorant `L1` to the literal identity-canonical full-tail majorant premise
without changing the root, retained class, tail count, measure, or
normalization.  Literal source measurability remains separate.

For the retained-operator seam, the authoritative ignored experiment is
`tmp/RetainedComplementFiberCarrierRelabelScratch.lean`, frozen at 880 lines
and 38,824 bytes, SHA-256
`65ccb3ae2d0cc02a4f9ed0d51299101adf86869eb1cc0f6f836282149b69e6ce`.
Its strict audit passes.  It has already proved privately: the exact
root-fixed tail relabeling on all three label presentations; preservation of
physical regular/error representatives; regular/error pair and retained
quotient equivalences; projection commutation; and the induced genuine
discarded-complement-fiber equivalences.  Productionize a conservative
generic root-fixed API exposing the pair, retained, and fiber equivalences,
the projection theorem, and the exact target characterization.  Do not copy
the `scratch` names or expose construction-only helpers unnecessarily.

After the public carrier API, prove covariance for each strict physical
error-pair operator as a separate theorem.  The equivalence alone does not
give operator conjugacy.  Keep the regular bridge residuals and their
off-support target-zero implication separate; aggregate cancellation cannot
replace either termwise obligation.

Continue in the locked pages-48--49 order: exact tail transport and genuine
integration first yield equation (5.38), Proposition 4.5(4) is applied only
to the resulting integrated `L1` expression, and equation (1.11) acts only
afterward on the factorial tail series toward equation (5.39).  Do not add
pointwise flow removal, orbit constancy, root integration, or hidden sums
over tail counts or classes.  Proposition 5.12 and final integrated
verification remain open.

### Exact 10-path staged-index joint-majorant handoff closure

The exact 10-path staged index passes `scripts/verify.sh` gates 1 through 10
with exit code 0.  Record 9,217 build jobs, 561 umbrella modules, 562 trust-
audited files, a 561-module/1,068-internal-edge import DAG, 4,048 audited
declarations depending only on `Classical.choice`, `Quot.sound`, and
`propext`, and 6,201 blueprint declarations.  English passes on 15 files;
documentation links pass on 15 files and 10 local links.  Gate 9 has the
expected `Examples`-absent skip, and gate 10 is clean.

Use the authoritative final freeze of
`Proposition512Equation538PhysicalActualErrorPaperRootMajorantJointIntegrability.lean`:
451 lines/21,593 bytes, SHA-256
`f4d647e66e0e258237b9c2f2bb493700e9019b05580cb0f414d587142d5edaa5`.
Root exact-byte strict validation passes.  The sole change from the earlier
source record is removal of the EOF empty line, so every theorem and proof
byte is unchanged.  This supersedes SHA-256
`2ec1ecacfeb86a09573b5381082b4e9da97f038e3a0b026383c54ac1b555af65`
and 452 lines/21,594 bytes wherever they appear above.  Continue from the
same joint-measurability, public carrier API, target-characterization, and
operator-covariance frontiers; Proposition 5.12 remains open.

### Handoff after the joint charts and retained-carrier production freeze

Resume from these three authoritative owner-frozen sources; integrated
metrics must be added only after root verification of the exact staged
index.

1. `Proposition512Equation538PhysicalActualErrorPaperRootJointMeasurability.lean`
   is 301 lines/14,928 bytes, SHA-256
   `614a3c88ff51846ae238a77b5326940c2e6dddb653ed6960f36cc61895a12a14`,
   with two imports, four public theorems, and two private lemmas.  It proves
   full-output and fixed-root joint measurability of the exact realized
   source and supported majorant from the two literal per-branch
   `Measurable` families.  The source-series equality and finite enumeration
   are exact; the majorant input remains `|density|`.  Do not replace either
   branch premise by slice integrability or by a completed-sum statement.
2. `Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorantJointTransport.lean`
   is 537 lines/25,541 bytes, SHA-256
   `2677332ccf7896050e72d1aa3f732569f5c92a414270041603f23179647319c3`,
   with three imports, one public theorem, and six private mechanics.  It
   specializes the zero-boundary supported joint-`L1` theorem and transports
   it through the exact nonroot, head-tail, and finite-cast charts.  The
   fixed-root three-region square identifies the result with the literal
   identity-canonical majorant, density, carrier, and volume.  Joint
   `AEStronglyMeasurable` is still explicit.
3. `Proposition512Equation538PhysicalRetainedComplementFiberCarrierRelabel.lean`
   is 1,248 lines/59,401 bytes, SHA-256
   `83f06675661b5ad92c5a80a69165e55f12c6b999dcc343914f9ba39916622bf7`,
   with two imports, 21 public declarations, and 36 private mechanics.  Use
   its root-fixed zero-/one-/natural-label permutations, Definition-5.37
   bridges, regular/error pair and retained equivalences, complete target
   characterizations, projection laws, and genuine complement-fiber
   equivalences.  These are pure carrier tools; do not infer operator
   covariance from them.

Owner-local strict and target builds, import-only API and permitted-axiom
probes, private-surface and forbidden-token checks, and independent semantic
audits pass for all three files.  The next theorem-facing work is to prove
full-output `Measurable` for the genuine actual and discarded-majorant
branches, transport or construct the literal source joint measurability, and
prove the strict pair-operator covariance/conjugacy independently.  Preserve
the printed pages-48--49 order: exact tail transport and integration for
equation (5.38), Proposition 4.5(4) only on the integrated `L1` expression,
then equation (1.11) on the factorial series toward equation (5.39).
Proposition 5.12 remains open.

### Exact 11-path staged-index final handoff closure

The exact 11-path staged index passes `scripts/verify.sh` gates 1 through 10
with exit code 0.  Carry forward the authoritative metrics: 9,220 build jobs,
564 umbrella modules, 565 trust-audited files, a 564-module/1,075-internal-
edge import DAG, 4,074 audited declarations depending only on
`Classical.choice`, `Quot.sound`, and `propext`, and 6,227 blueprint
declarations.  English passes on 15 files; documentation links pass on 15
files and 10 local links.  Gate 9 has the expected `Examples`-absent skip,
and gate 10 is clean.  This supersedes the instruction above to await
integrated metrics.

Use the corrected authoritative identity-canonical joint-transport freeze:
`Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorantJointTransport.lean`
is 537 lines/25,541 bytes, SHA-256
`2677332ccf7896050e72d1aa3f732569f5c92a414270041603f23179647319c3`.
Root exact-byte strict validation passes.  Its theorem and proof bytes are
unchanged; only the EOF empty line was removed from the provisional 538-
line/25,542-byte SHA-256
`655799e4e8da4c1d114365b8b0378ab39bc794bbfa2a318fc919412c9c51f40c`.
The joint-measurability and retained-carrier hashes remain
`614a3c88ff51846ae238a77b5326940c2e6dddb653ed6960f36cc61895a12a14`
and
`83f06675661b5ad92c5a80a69165e55f12c6b999dcc343914f9ba39916622bf7`.
Continue from the same branch-output measurability, literal-source joint
transport, pair-operator covariance, pages-48--49 ordering, and open
Proposition 5.12 frontiers.

### Handoff after finite-branch class-first and covariance reduction

Resume from these three additional authoritative source freezes.  Do not add
final integrated metrics until the root verifies the exact staged index.

1. `Proposition512Equation538PhysicalActualErrorPairOperatorCovariance.lean`
   is 457 lines/21,536 bytes, SHA-256
   `40edee0a5239122bd30d60d2eb13a79d9c75707366e450dbd1510041d7d89bb0`,
   with two imports, four public declarations, and four private mechanics.
   Use its carrier-derived genuine canonical-to-placement complement-fiber
   equivalence and the theorem that pairwise coordinate conjugacy suffices
   for retained normalization conjugacy.  Do not report pair covariance as
   proved: its coordinatewise field remains the residual premise.
2. `Proposition512Equation538PhysicalActualErrorFiniteBranchMeasurabilityProvenance.lean`
   is 134 lines/6,309 bytes, SHA-256
   `8bfc09d37700d6eca9a31b8d07e2f211dc4ba67934b40b3e6ff799fb63608418`,
   with one import, two public theorems, and no private declarations.  It
   rewrites a genuine realized actual branch as the unique selected
   reconstructed created operator and transports measurability from one raw
   equation-(5.25) representative of that physical class.  The raw
   representative measurability remains to be built.
3. `Proposition512Equation538PhysicalActualErrorFiniteBranchMeasurableClassFirst.lean`
   is 1,326 lines/65,141 bytes, SHA-256
   `77046e5c4ae0e0a12779d74a402c38585a28da528642695a7b9e52e5d293cea3`,
   with three imports, four public theorems, and 13 private mechanics.  It
   turns finite actual and majorant branch measurability into exact joint
   source/majorant measurability, transports the source to the literal
   identity-canonical full-tail `AEStronglyMeasurable` statement, obtains the
   zero-boundary majorant product `L1`, and constructs the general or first-
   layer class-first endpoint.  Preserve all branch-measurability,
   `zeroBoundary`, `operatorConjugacy`, dynamics-equivariance, and first-layer
   quantifiers exactly as exposed.

Keep `tmp/PhysicalActualErrorFiniteBranchMeasurabilityLowerSeam.lean`
ignored.  Its 343 lines/16,571 bytes have SHA-256
`4b60bf7527547de52f0f7f782cf7d197950ca88438ee19e42b173852165ce283`.
The generic experiment is not a production result.  The next lower analytic
work must construct measurable finite inverse branches, the truncated
indicator, the allowed/noninteraction multiplier, and the preceding signed
density.  The supported majorant additionally requires an explicit
equivalence between its abstract discarded/unsigned blocks and concrete
flow-factor blocks.

Read the locked source in its printed order before closing any seam.  Page 44
passes from equation (5.25) to the one-to-one pair in equation (5.26), and
Remark 5.13 explicitly says that the Penrose term can be nonconstant across
a class.  Pages 48--49 establish equation (5.38), then invoke Proposition
4.5(4) on the integrated `L1` quantity, then use equation (1.11) toward
equation (5.39).  Continue the independent regular off-support and signed-
Penrose analytic work, weighted-majorant infinite-tail control, and the outer
source/majorant assembly and summations.  Proposition 5.12 remains open.

The three production freezes pass owner-local strict trust-zero,
warnings-as-errors, target, import-only public-surface, permitted-axiom,
private-surface, forbidden-token, and whitespace gates.  Treat those as
source validation only; the root still owns final staged-index integration
and metrics.

### Exact 11-path staged-index final handoff closure

The root's exact 11-path staged index passes `scripts/verify.sh` gates 1
through 10 with exit code 0.  Carry forward 9,223 build jobs, 567 umbrella
modules, 568 trust-audited files, a 567-module/1,081-internal-edge import DAG,
4,084 audited declarations depending only on `Classical.choice`,
`Quot.sound`, and `propext`, and 6,237 blueprint declarations.  English
passes on 15 files; documentation links pass on 15 files and 10 local links.
Gate 9 has the expected `Examples`-absent skip, and gate 10 is clean.  This
supersedes the instruction above to await final integrated metrics.

Continue from the unchanged authoritative hashes
`40edee0a5239122bd30d60d2eb13a79d9c75707366e450dbd1510041d7d89bb0`
for pair-operator covariance reduction,
`8bfc09d37700d6eca9a31b8d07e2f211dc4ba67934b40b3e6ff799fb63608418`
for finite-branch measurability provenance, and
`77046e5c4ae0e0a12779d74a402c38585a28da528642695a7b9e52e5d293cea3`
for finite-branch measurable class-first.  Verification does not close the
raw actual and majorant branch-measurability work, pairwise operator
covariance, or `zeroBoundary`.  Proposition 5.12 remains open.

### Handoff after selected-raw and fixed-tail upper reductions

Resume from these two additional authoritative production freezes.  Do not
record final integrated-project metrics until the root performs integration.

1. `Proposition512Equation538PhysicalActualErrorSelectedRawBranchMeasurability.lean`
   is 407 lines/20,198 bytes, SHA-256
   `28a41540150212ecaedcd9db14dceafc7a7b9fe2b6247996e9c7037bd3782fff`,
   with one necessary import, eight public declarations, and no private
   declarations.  Use its multiplicity-preserving finite inverse-fiber
   presentation to convert the exact flow-preimage `tsum` into a finite
   measurable sum.  The selected equation-(5.25) raw representative then
   needs exactly the inverse-branch presentation, measurable truncated
   indicator, measurable reconstructed `A_L(F)` multiplier, and full
   `Measurable` density.  `Quotient.out` and the equation-(5.26) range
   equivalence avoid any all-representatives premise.  The first-layer
   endpoint supplies density measurability from equation (1.7); at a general
   layer it remains an explicit input.  Next work must construct the three
   selected geometric/mechanical measurability inputs rather than infer them
   from summability, integrability, or an almost-everywhere statement.
2. `Proposition512Equation538PhysicalActualErrorFiniteBranchUpperClassFirst.lean`
   is 1,443 lines/71,793 bytes, SHA-256
   `f4a28c6f68418f02471413cc1687be13936e62084c33508cde2f5cb0ef150c72`,
   with one necessary import, four public theorems, ten private mechanics,
   and no structure.  Use its pure joint-integrability transport or its
   primitive-upper-integrability plus joint-`AEStronglyMeasurable` wrapper
   at a fixed tail count.  The general and first-layer finite-branch class-
   first endpoints no longer require `zeroBoundary`, but branch
   measurability and `operatorConjugacy` remain; the general endpoint still
   requires dynamics equivariance.  Do not describe this as a construction
   of the cross-`k` `majorant_nonroot_l1` family, a zero-extended normalized-
   tail boundary, or an off-support equality for the abstract majorant.

Keep `tmp/PhysicalActualErrorCreatedRangeCovarianceLowerSeam.lean` ignored.
It is frozen at 574 lines/28,325 bytes, SHA-256
`c54b3a62ade4652312d554d898c9b6177725e8bf0cf10f95fb710e227589d6c6`.
Its strict proof shows that public pair covariance follows from this exact
unbuilt package: (A) a strict error-created-class relabeling equivalence,
selected raw representatives, and their quotient-class equalities; (B) a
commuting equation-(5.26) forward-map square; and (C) raw equation-(5.25)
covariance for the prescribed flow, truncated indicator, reconstructed
`A_L(F)` multiplier, and sign-carrying molecule-data isomorphism.  The proof
handles the complement of the realized forward range by zero extension,
but constructs none of A--C.

Do not try to fill package C merely by invoking Definition 5.7(2c).  That
interface requires a component-order-preserving relabeling, whereas the
equation-(5.37) normalization transport is an arbitrary root-fixed tail
permutation.  A new theorem must connect this actual permutation and the
selected created representatives to the within-component order condition,
or a different exact representation bridge must be supplied.

Both production files pass owner-local trust-zero and warnings-as-errors
compilation, 8,904-job and 9,004-job target builds respectively, import-only
public API and permitted-axiom probes, private-surface and import-necessity
checks, and forbidden-token, diff, whitespace, and EOF hygiene.  Read the
locked pages in order: establish equation (5.38), apply Proposition 4.5(4)
to the integrated `L1` expression, then use equation (1.11) toward equation
(5.39).  Remark 5.13 says that the Penrose term need not be constant across
a class.  Proposition 5.12 remains open.

### Exact staged-index closure for the selected-branch and fixed-k upper checkpoint

The exact ten-path staged index passed `scripts/verify.sh` 10/10 with exit
code zero: 9,225 jobs; 569 umbrella modules; 570 trust files; a 569-module,
1,083-edge DAG; 4,096 declarations using only `Classical.choice`,
`Quot.sound`, and `propext`; 6,249 blueprint declarations; 15 English files;
and 15 linked documentation files with 10 local links.  Gate 9 explicitly
skipped the absent examples file and gate 10 was clean.  This supersedes all
pending metrics in this checkpoint while preserving the documented branch-
measurability, pair-covariance, cross-`k` zero-boundary, and Proposition 5.12
frontiers.

### Handoff after cross-tail L1 production and the order audit

Resume with
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorCrossTailMajorantL1.lean`
as the authoritative source: 538 lines/26,247 bytes, SHA-256
`426107f0d9c2abfcf3aa463f2148fc956ed196ffc34f22b6ecc3961b114f5f62`,
one import, four public theorems, one private theorem, and one private
`SigmaFinite` instance.  Its strict trust-zero warnings-as-errors check,
9,005-job target build, and public axiom audit pass with only
`Classical.choice`, `Quot.sound`, and `propext`.  Do not add final integrated-
project metrics at this checkpoint.

Use the production chain in its proved direction.  The generic theorem
turns a nonnegative pointwise `HasSum`, termwise
`AEStronglyMeasurable`, and an integrable target into term integrability and
summability of the integrals of norms.  The sector theorem applies this to
the physical majorant.  The realized-support equality transfers it to the
paper-root zero extension, the next theorem supplies the zero-extended
cross-tail boundary, and the final theorem constructs the complete
`zeroBoundary`.  To invoke that final theorem, construct joint
`AEStronglyMeasurable` for every exact `M`, `support`, `root`, and `k`.
Identity-normalized anchor data alone does not discharge this global family.

Keep `tmp/SelectedRawUpperClassFirstScratch.lean` ignored.  It is frozen at
557 lines/27,240 bytes, SHA-256
`c65a7ad122e2e2211268fda97b0567e326ab17a094fabea3289d0b2ec5f5f08f`,
and its strict check passes, but it is not production.  Next selected-raw
work must construct the finite inverse branches, truncated indicator, and
reconstructed `A_L(F)` multiplier.  General-layer density measurability and
majorant-branch measurability also remain explicit.

Keep `tmp/NormalizationOrderPreservingBridgeScratch.lean` ignored.  It is
frozen at 586 lines/28,222 bytes, SHA-256
`ad8101d12062b778605f062c2568d987b670bfe837b451aea47a7357f1d4b0db`,
and its strict check passes with only the permitted axiom trio.  Definition
5.7(2c) on locked page 41 requires within-component label order.  The
identity-orbit equation-(5.37) normalization on pages 48--49 supplies only
an arbitrary root-fixed isomorphism.  The scratch proves a conservative
order-preserving transport to a source-dependent point of the full Remark-
5.13 orbit, but Remark 5.13 on page 48 prevents replacing that point by the
identity orbit.  Do not promote the audit-only identity-order condition or
the orbit-valued theorem yet: neither supplies the created-class relabeling,
the page-44 equation-(5.26) square, or raw flow/indicator/`A_L(F)`
covariance.

Follow the locked proof order exactly: equation (5.38), Proposition 4.5(4)
on the integrated `L1` quantity, equation (1.11), then equation (5.39).
Proposition 5.12 remains open.

### Exact nine-path cross-tail integrated handoff closure

The exact staged index consists of `Boltzmann.lean`,
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorCrossTailMajorantL1.lean`,
`blueprint/lean_decls`, `docs/ASSUMPTIONS.md`, `docs/FABLE5_HANDOFF.md`,
`docs/MOLECULE_SCOPE.md`, `docs/PAPER_TO_LEAN.md`, `docs/PROGRESS.md`, and
`scripts/AxiomAudit.lean`.  On this exact nine-path index,
`scripts/verify.sh` passes all ten gates with exit code zero: 9,226 build
jobs, 570 umbrella modules, 571 trust-audited files, a 570-module/1,084-
internal-edge import DAG, 4,100 axiom-audited declarations using only
`Classical.choice`, `Quot.sound`, and `propext`, and 6,253 blueprint
declarations.  English passes on 15 files; documentation links pass on 15
files and 10 local links.  Gate 9 skips because `Examples` is absent, as
expected, and gate 10 is clean.  These results supersede every pending or
source-only handoff metric above.

The authoritative production source remains unchanged at SHA-256
`426107f0d9c2abfcf3aa463f2148fc956ed196ffc34f22b6ecc3961b114f5f62`.
Resume from the same theorem-facing frontier: construct the all-`M`, all-
`support`, all-`root`, all-`k` joint-measurability family rather than relying
on identity anchors; discharge the selected inverse, indicator, `A_L(F)`,
general-density, and majorant inputs; and separately build the strict
created-class/equation-(5.26)/raw-covariance package.  Keep both scratches
nonproduction.  Proposition 5.12 remains open.
