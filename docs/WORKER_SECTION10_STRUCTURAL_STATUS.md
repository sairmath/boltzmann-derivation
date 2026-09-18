# Section 10 structural input worker

The original checkpoint below is historical. The subsequent quantitative,
physical, literal-cycle, error-source and cutting-convention work is recorded
in [SECTION10_CONTINUATION.md](SECTION10_CONTINUATION.md). The final
[Section 10 source checklist](SECTION10_SOURCE_CHECKLIST.md) covers every
statement and separates the remaining dependencies on other chapters.

Worktree: `boltzmann-worker-section10-structural`.
Branch: `worker/section10-structural`.
Baseline: `60b214e02988b1d21598705948347951c3d7afb5`.
Locked source: arXiv:2408.07818v3, printed pages 95--99, read together
with Definitions 3.11, 3.13, 3.18--3.20 and Proposition 5.18 / (5.72).
The locked PDF SHA-256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Figures 18--19 were also inspected visually.

## Scope and milestone status

This worker implements the assigned structural scope. It does not claim
an unconditional proof of all of Proposition 10.4 or of the paper. All new production modules
are under `Boltzmann/Molecule/Section10/`. Existing core definitions,
physical-realization files, quantitative P7.2 files, and cutting algorithms
are unchanged.

| Milestone | Proved scope / implementation | Remaining boundary |
|---|---|---|
| A: initial links | Actual old forest on exact H0; close-component sorting within each original tree; actual new bottom endpoints, degree one or two and support; preserved component partition; pointwise product and finite-sum majorants; full position-independent family and factorial/log count; uniform logarithmic smallness | Closed under the displayed positive-small-epsilon and quantitative support-size hypotheses; no Proposition 7.2 count is claimed |
| B: intervals | Physical layer intervals and selected whole-component unions; traversal convexity, same-line connectivity, unique intersected component, and composition with equality distinguished | Closed for original physical layers. The concrete Definition 12.8 refined-layer construction is absent from this baseline |
| C: structural conclusions | Genuine-cycle localization to an actual C-anchor's exact cluster; seriality at O; regular recollision cap; complete occurrence/root/component facts; actual new bottom degrees; arbitrary-support closed-prefix alternative including regular top | Regular structural clauses (3)--(9) are covered with the actually constructed candidate. Error cap and (9) retain the below-top restriction. Physical clause (2) and quantitative clause (1) remain external |
| D: consumers | Existing Section 11 exceptional-component count with coverage/uniqueness discharged; closed-prefix connected-crossing coverage with actual initial-link remainder; existing Section 12 reachability, piece-shape and trace-count consumers with bundled structure discharged | Closed for the specified available consumers under the stated interval, fullness, physical and execution inputs. No absent refined-layer bundle or complete cutting algorithm is claimed |

All 35 production modules have passed strict compilation with default
resources. The table gives the exact mathematical scope; full branch
verification is a separate gate below. Scratch files are not deliverables.

## Representation and premise review

- The original forest adapter uses every literal old link and the exact
  incident physical-label support `H0`. Loop exclusion implies singleton
  support is impossible. Empty support remains allowed.
- The full replacement family consists of unordered distinct pair sets on
  exactly that support. Its size bound does not depend on positions. It
  permits cycles, as the printed degree condition does; the separately
  constructed replacement is required to be a path forest. No old/new
  endpoint-preserving edge isomorphism is asserted.
- New link identities are candidate pairs. The bottom-end readers preserve
  physical labels, exact support, nonduplication, and degrees one or two on
  actual original bottom ends. The product-majorizing choice is constructed separately and combined
  with these literal bottom-degree conclusions in
  `exists_initialLinkNormalization_of_exactF_or_error`.
- The relaxed cutoff is `epsilon^(1-upsilon)` and the far value remains
  `epsilon^upsilon`. Both original and relaxed factors retain the existing
  explicit equality convention. The strict finite-size condition is
  `epsilon * |H0| < epsilon^(1-upsilon)`, with a proved uniform threshold
  under a fixed logarithmic size bound.
- The regular-F actual support-size bridge uses
  `initialLinkLabelSet_card_le_exactSizeCap`, feeding the existing exact
  particle-line bound `sum (particleCap k * clusterCap k^2)` into both
  factorial and power candidate-family bounds. It does not infer an
  error-top recollision cap or the Proposition 7.2 total count.
- `exists_uniform_proposition101_of_log_support_bound` combines the scalar
  threshold with the actual molecule finite-sum theorem. Its threshold is
  chosen before the molecule, labelings, boundary choices and configuration;
  the displayed logarithmic support-size bound remains explicit.
- The logarithmic candidate count assumes `1 <= |log epsilon|`, a
  nonnegative fixed exponent `C`, and `|H0| <= rho <= |log epsilon|^C`.
  It gives the explicit exponent `2*C*rho`. These are scalar/combinatorial
  statements and do not prove the separate Proposition 7.2 input.
- Interval statements retain original atom, bond, line and quotient
  identities. Actual connection needs actual intersection; an atomless
  line does not acquire a self-connection by reflexivity. Empty intervals
  and empty selected component families are covered.
- Genuine single-layer cycles retain distinct original atom and bond
  identities and cyclic adjacency. The localization theorem supplies an
  actual C-atom on the same cycle and identifies every original cycle bond
  owner with its exact cluster. Parallel two-bond cycles are admitted;
  parent acyclicity excludes one-bond loops. No separate C-skeleton edge
  bijection or cycle-enumeration theorem is asserted.
- The closed-prefix cycle step uses an actual erased original bond and a
  path avoiding that bond. Layer separation excludes it from both local
  regions, and ownership by the distinct second line excludes it from the
  connecting line path. A repeated endpoint alone is not used as a cycle.
- Existing exact membership stores `AllParticleLinesHaveNonemptyLifespan`,
  including atom-free lines. Occurrence projects this inherited source
  boundary; it is not derived anew from raw local well-formedness. A fixed
  root-label set H still needs the paper's separate `r(M) = H` hypothesis.
- The regular `ExactIsFRepresentative` supplies all needed B/D clauses at
  every physical layer. The error predicate supplies D only below its top.
  Its top condition replaces clause (1a), so no top recollision cap is
  inferred from it. The precise mismatch is the sentence on printed page
  97 claiming unchanged (1a)--(1d), compared with Definition 3.20(2) on
  page 32. The proven error cap and root alternative keep the below-top
  restriction. No core membership predicate is strengthened.
- Section 11 root coverage of selected interval components uses only the
  common B clause, so it remains valid at the error top. Its atom-component
  carrier is stated explicitly; it is not identified with the complete
  temporal quotient containing atom-free line components.
- The Section 12 adapters work for bundled full molecules, without an
  unused exact-F premise. Physical `NoTwoOvSegments` remains explicit for
  piece shapes. Actual reachability, steps and traces are retained. The
  count theorem retains connectedness, and equality to one also requires
  a nonempty atom carrier and a complete trace.

## Source and consumer boundary

At this baseline, Section 11 has actual `ToyLayer*` consumers and Section 12
has the reviewed `Prop122` / `FourCount` prefix. The wider abstract
Proposition 10.4 / refined-layer interfaces mentioned in the handoff are
not in production at this commit. The worker therefore instantiates the
available consumers directly without importing unmerged worker branches.

The physical no-two-ov-segments result, Proposition 7.2 total count, and
cutting algorithm implementations remain assigned elsewhere. No physical
flow, Alexander, BFK, density-transport, or analytic oracle is introduced
by these new structural modules.

## Exact source/consumer dependency review

The field-by-field review is provided in
[SECTION10_STRUCTURAL_REVIEW.md](SECTION10_STRUCTURAL_REVIEW.md). It lists
executable baseline reuse for every sentence of clauses (5)--(7), actual
consumer calls, and exactly which premises those calls discharge.

## Verification receipts

All 35 new production files passed
`lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false`, with
default resources and no trust, linter or resource bypass. The final total
import entry passed the same strict command. No production source changed
after its strict receipt; all working-tree and staged source hashes match
[the frozen snapshot](STATEMENT_FREEZE.md).

| Final process | Session | Exit code |
|---|---:|---:|
| Complete `bash scripts/verify.sh` | 27118 | 0 |
| Strict `Boltzmann.lean` compilation | 34486 | 0 |
| Strict audit of all 204 new explicit public declarations | 58292 | 0 |

Every process was explicitly reaped. Full verification passed all ten
repository gates, including the 18,463-declaration tracked axiom audit.
The separate 204-declaration audit has exactly the names in the inventory
below, with no missing or additional results. Both audits use only
`propext`, `Classical.choice` and `Quot.sound`. The baseline has no
`Boltzmann/Examples.lean`; the script explicitly skipped that optional
target rather than claiming it compiled.

Final verification summaries:

- Build completed successfully (11577 jobs).
- Umbrella import check passed (2921 modules).
- Trust audit passed (2922 Lean files).
- Import-layer check passed (2921 modules, 6097 internal edges).
- Axiom audit passed (18463 declarations; permitted axioms used: Classical.choice, Quot.sound, propext).
- English-documentation check passed (29 files).
- Documentation-link check passed (33 files, 492 local links).
- Blueprint declaration check passed (20616 declarations).
- No Boltzmann/Examples.lean yet; skipping the explicit examples target.
- All local verification checks passed.

Local receipt logs (ignored build artifacts) and SHA-256:

| Log under `tmp/section10-structural/` | SHA-256 |
|---|---|
| `verify.log` | `6a27adbc5ad4e6293914106d081bf77e5343cdc1e572c40e5d7b2205f8703252` |
| `umbrella-strict.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `public-axiom-audit.log` | `34ad02824ca6672aaa70a3eb461850080297e99801dd8df01b63c728bba39c20` |

The worktree uses its own `.lake/build`; the pinned toolchain, manifest
and Lake configuration are unchanged. Public registration adds exactly
204 names to each registry without removing or changing baseline entries.
Only new Section 10 production modules, generated imports, registration
and the named English delivery documents are changed. No merge or push
was performed.

## Explicit public declaration inventory

The inventory includes named instances and excludes private helpers and
compiler-generated structure projections. The completed compiler and axiom checks
validated every listed fully qualified name.

### [ConnectionComposition](../Boltzmann/Molecule/Section10/ConnectionComposition.lean)

- `Boltzmann.Molecule.RawIncidence.section10_linesConnectedVia_self_iff`
- `Boltzmann.Molecule.RawIncidence.section10_atomless_not_intersects`
- `Boltzmann.Molecule.RawIncidence.section10_atomless_not_connected`
- `Boltzmann.Molecule.RawIncidence.section10_linesConnectedVia_trans_of_sameLine`
- `Boltzmann.Molecule.RawIncidence.section10_eq_or_linesConnectedVia_trans`
- `Boltzmann.Molecule.RawIncidence.section10_distinct_linesConnectedVia_of_composition`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_connection_composition`
- `Boltzmann.Molecule.LayerData.section10IntervalComponentUnion_connection_composition`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_distinct_connection`

### [ExactConnectionAlternative](../Boltzmann/Molecule/Section10/ExactConnectionAlternative.lean)

- `Boltzmann.Molecule.MoleculeData.regularClosedPrefix_connection_alternative_of_clauses`
- `Boltzmann.Molecule.LabeledMolecule.exactF_closedPrefix_connection_alternative`
- `Boltzmann.Molecule.LabeledMolecule.exactFError_closedPrefix_connection_alternative`

### [ExactLayerCycleLocalization](../Boltzmann/Molecule/Section10/ExactLayerCycleLocalization.lean)

- `Boltzmann.Molecule.MoleculeData.ExactLayerBondCycle`
- `Boltzmann.Molecule.MoleculeData.ExactLayerBondCycle.entryLine`
- `Boltzmann.Molecule.MoleculeData.ExactLayerBondCycle.single_cluster`
- `Boltzmann.Molecule.MoleculeData.ExactLayerBondCycle.exists_C_atom`
- `Boltzmann.Molecule.MoleculeData.ExactLayerBondCycle.serial_at_O`
- `Boltzmann.Molecule.MoleculeData.ExactLayerBondCycle.single_cluster_C_atoms`
- `Boltzmann.Molecule.MoleculeData.ExactLayerBondCycle.cluster_anchor`
- `Boltzmann.Molecule.MoleculeData.exactLayerBondCycle_singleton_impossible`
- `Boltzmann.Molecule.LabeledMolecule.exactF_layerCycle_structure`
- `Boltzmann.Molecule.LabeledMolecule.exactFError_layerCycle_structure`

### [ExactLayerCyclePaths](../Boltzmann/Molecule/Section10/ExactLayerCyclePaths.lean)

- `Boltzmann.Molecule.MoleculeData.exactLayer_line_eq_of_connection_avoiding_O`
- `Boltzmann.Molecule.MoleculeData.exactLayer_serial_at_O_of_avoiding_connection`

### [ExactReplacementConnectionAlternative](../Boltzmann/Molecule/Section10/ExactReplacementConnectionAlternative.lean)

- `Boltzmann.Molecule.LabeledMolecule.exactF_closedPrefix_connection_alternative_replacement`
- `Boltzmann.Molecule.LabeledMolecule.exactFError_closedPrefix_connection_alternative_replacement`

### [ExactStructuralConsequences](../Boltzmann/Molecule/Section10/ExactStructuralConsequences.lean)

- `Boltzmann.Molecule.MoleculeData.ExactIsFRepresentative.section10_cluster_recollision_le`
- `Boltzmann.Molecule.MoleculeData.ExactIsFErrorRepresentative.section10_cluster_recollision_le_below_top`
- `Boltzmann.Molecule.MoleculeData.section10_clauseB_of_exactF_or_error`
- `Boltzmann.Molecule.MoleculeData.section10_occurs_somewhere_of_exactF_or_error`
- `Boltzmann.Molecule.MoleculeData.section10_component_root_of_exactF_or_error`
- `Boltzmann.Molecule.MoleculeData.section10_component_count_le_roots_of_exactF_or_error`
- `Boltzmann.Molecule.MoleculeData.section10_roots_eq_adjacent_occurrences`

### [InitialLinkBottomReaders](../Boltzmann/Molecule/Section10/InitialLinkBottomReaders.lean)

- `Boltzmann.Molecule.Section10.initialLinkReplacementLineEmbedding`
- `Boltzmann.Molecule.Section10.initialLinkReplacementBottomEmbedding`
- `Boltzmann.Molecule.Section10.initialLinkReplacementBottomEmbedding_label`
- `Boltzmann.Molecule.Section10.InitialLinkReplacementEdge`
- `Boltzmann.Molecule.Section10.initialLinkReplacementBottomEndpoints`
- `Boltzmann.Molecule.Section10.initialLinkReplacementBottomEndpoints_injective`
- `Boltzmann.Molecule.Section10.initialLinkReplacementBottomEndpoints_labels`
- `Boltzmann.Molecule.Section10.initialLinkReplacementBottomEndpoints_not_diag`
- `Boltzmann.Molecule.Section10.initialLinkReplacementBottomPairs`
- `Boltzmann.Molecule.Section10.initialLinkReplacementBottomPairs_degree`
- `Boltzmann.Molecule.Section10.initialLinkReplacementBottomPairs_support_iff`
- `Boltzmann.Molecule.Section10.formsInitialLinkWithin_iff_replacement_bottom_pairs`

### [InitialLinkCloseComponent](../Boltzmann/Molecule/Section10/InitialLinkCloseComponent.lean)

- `Boltzmann.Molecule.Section10.initialLinkCloseComponent_distance_le_card`
- `Boltzmann.Molecule.Section10.initialLinkCloseComponent_relaxedFactor_eq_one`

### [InitialLinkComponentAssembly](../Boltzmann/Molecule/Section10/InitialLinkComponentAssembly.lean)

- `Boltzmann.Molecule.Section10.initialLinkComponentSubgraph_isForest`
- `Boltzmann.Molecule.Section10.initialLinkOriginalComponentEdgeEquiv`
- `Boltzmann.Molecule.Section10.initialLinkOriginalComponent_product`
- `Boltzmann.Molecule.Section10.initialLinkComponentReplacement`
- `Boltzmann.Molecule.Section10.initialLinkComponentReplacement_isForest`
- `Boltzmann.Molecule.Section10.initialLinkComponentReplacement_sameComponent_iff`
- `Boltzmann.Molecule.Section10.initialLinkComponentReplacement_product`
- `Boltzmann.Molecule.Section10.originalInitialForest_component_card_two_le`
- `Boltzmann.Molecule.Section10.initialLinkOriginalComponentPaths`
- `Boltzmann.Molecule.Section10.initialLinkOriginalComponentPaths_isForest`
- `Boltzmann.Molecule.Section10.initialLinkOriginalComponentPaths_sameComponent_iff`

### [InitialLinkComponentGraph](../Boltzmann/Molecule/Section10/InitialLinkComponentGraph.lean)

- `Boltzmann.Molecule.Section10.InitialLinkReplacement.graph`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.relabelEdgeEquiv`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.relabelGraphIso`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.relabel_isForest`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.relabel_sameComponent_iff`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.relabel_product`
- `Boltzmann.Molecule.Section10.initialLinkRelabeledPath_isForest`
- `Boltzmann.Molecule.Section10.initialLinkRelabeledPath_sameComponent`

### [InitialLinkExactSize](../Boltzmann/Molecule/Section10/InitialLinkExactSize.lean)

- `Boltzmann.Molecule.Section10.initialLinkLabelSet_card_le_lineCount`
- `Boltzmann.Molecule.Section10.initialLinkLabelSet_card_le_exactSizeCap`
- `Boltzmann.Molecule.Section10.initialLinkReplacement_card_le_exactSizeCap_factorial`
- `Boltzmann.Molecule.Section10.initialLinkReplacement_card_le_exactSizeCap_pow`

### [InitialLinkFamilyLogBound](../Boltzmann/Molecule/Section10/InitialLinkFamilyLogBound.lean)

- `Boltzmann.Molecule.Section10.initialLinkReplacement_card_le_rpow`
- `Boltzmann.Molecule.Section10.initialLinkReplacement_card_le_log`

### [InitialLinkForestDeletion](../Boltzmann/Molecule/Section10/InitialLinkForestDeletion.lean)

- `Boltzmann.Molecule.Section10.initialLinkForest_edgeSubgraph_isForest`
- `Boltzmann.Molecule.Section10.initialLinkForest_deleted_edge_component_count`

### [InitialLinkForestMajorant](../Boltzmann/Molecule/Section10/InitialLinkForestMajorant.lean)

- `Boltzmann.Molecule.Section10.initialLinkPairDistance_map`
- `Boltzmann.Molecule.Section10.exists_initialLinkForest_majorant`
- `Boltzmann.Molecule.Section10.initialLinkForest_factor_le_sum`

### [InitialLinkGroupedOrder](../Boltzmann/Molecule/Section10/InitialLinkGroupedOrder.lean)

- `Boltzmann.Molecule.Section10.exists_initialLinkGroupedEnumeration`
- `Boltzmann.Molecule.Section10.initialLinkOrderExits`
- `Boltzmann.Molecule.Section10.initialLinkOrderExits_strictMono`
- `Boltzmann.Molecule.Section10.initialLinkOrderExits_card_le`

### [InitialLinkOriginalSupport](../Boltzmann/Molecule/Section10/InitialLinkOriginalSupport.lean)

- `Boltzmann.Molecule.Section10.originalInitialForest_loopFree`
- `Boltzmann.Molecule.Section10.originalInitialForest_exists_other`
- `Boltzmann.Molecule.Section10.originalInitialForest_not_singleton`
- `Boltzmann.Molecule.Section10.actualInitialLinkSupport_not_singleton`
- `Boltzmann.Molecule.Section10.originalInitialLink_product_on_exactSupport`

### [InitialLinkPath](../Boltzmann/Molecule/Section10/InitialLinkPath.lean)

- `Boltzmann.Molecule.Section10.initialLinkPathPairs`
- `Boltzmann.Molecule.Section10.mem_initialLinkPathPairs`
- `Boltzmann.Molecule.Section10.initialLinkPathPairs_loopFree`
- `Boltzmann.Molecule.Section10.initialLinkPathPairs_degree`
- `Boltzmann.Molecule.Section10.initialLinkPathReplacement`
- `Boltzmann.Molecule.Section10.initialLinkPathGraph`
- `Boltzmann.Molecule.Section10.initialLinkPathGraph_isForest`
- `Boltzmann.Molecule.Section10.initialLinkPathGraph_simpleGraph`
- `Boltzmann.Molecule.Section10.initialLinkPathGraph_sameComponent`

### [InitialLinkPathProduct](../Boltzmann/Molecule/Section10/InitialLinkPathProduct.lean)

- `Boltzmann.Molecule.Section10.InitialLinkPathStep`
- `Boltzmann.Molecule.Section10.initialLinkPathNext`
- `Boltzmann.Molecule.Section10.initialLinkPathStepPair`
- `Boltzmann.Molecule.Section10.initialLinkPathStepPair_injective`
- `Boltzmann.Molecule.Section10.initialLinkPathPairs_eq_step_image`
- `Boltzmann.Molecule.Section10.initialLinkPath_prod_eq_steps`
- `Boltzmann.Molecule.Section10.initialLinkPath_crossing_count`
- `Boltzmann.Molecule.Section10.initialLinkPath_product_ge_component_pow`
- `Boltzmann.Molecule.Section10.initialLinkPairDistance`
- `Boltzmann.Molecule.Section10.exists_initialLinkGroupedPath_product_bound`

### [InitialLinkPhysicalFactor](../Boltzmann/Molecule/Section10/InitialLinkPhysicalFactor.lean)

- `Boltzmann.Molecule.Section10.initialLinkSupportPosition`
- `Boltzmann.Molecule.Section10.initialLinkSupportPosition_pairDistance`
- `Boltzmann.Molecule.Section10.initialLinkFactor_eq_exactSupport_product`
- `Boltzmann.Molecule.Section10.initialLinkReplacementFactor`
- `Boltzmann.Molecule.Section10.initialLinkReplacementFactor_eq_support_product`

### [InitialLinkProductAccounting](../Boltzmann/Molecule/Section10/InitialLinkProductAccounting.lean)

- `Boltzmann.Molecule.Section10.InitialLinkRetainedClose`
- `Boltzmann.Molecule.Section10.initialLinkRetainedClose_le`
- `Boltzmann.Molecule.Section10.initialLinkDistanceFactor_eq_retainedClose`
- `Boltzmann.Molecule.Section10.initialLinkOriginalProduct_eq_far_pow`
- `Boltzmann.Molecule.Section10.initialLinkRelaxedProduct_ge_crossing_pow`

### [InitialLinkRelaxedFactor](../Boltzmann/Molecule/Section10/InitialLinkRelaxedFactor.lean)

- `Boltzmann.Molecule.Section10.initialLinkRelaxedThreshold`
- `Boltzmann.Molecule.Section10.initialLinkRelaxedFactor`
- `Boltzmann.Molecule.Section10.initialLinkRelaxedFactor_of_lt`
- `Boltzmann.Molecule.Section10.initialLinkRelaxedFactor_of_gt`
- `Boltzmann.Molecule.Section10.initialLinkRelaxedFactor_boundary_near`
- `Boltzmann.Molecule.Section10.initialLinkRelaxedFactor_boundary_far`
- `Boltzmann.Molecule.Section10.initialLinkRelaxedFactor_boundary_independent`
- `Boltzmann.Molecule.Section10.initialLinkRelaxedFactor_pos`
- `Boltzmann.Molecule.Section10.initialLinkFarFactor_le_relaxed`
- `Boltzmann.Molecule.Section10.initialLinkRelaxedFactor_le_one`
- `Boltzmann.Molecule.Section10.initialLinkDistanceFactor_le_relaxed`

### [InitialLinkReplacementFamily](../Boltzmann/Molecule/Section10/InitialLinkReplacementFamily.lean)

- `Boltzmann.Molecule.Section10.initialLinkNeighbors`
- `Boltzmann.Molecule.Section10.mem_initialLinkNeighbors`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.pairs_injective`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.finite`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.fintype`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.neighborCode`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.neighbors_eq_code`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.neighborCode_injective`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.card_le_pow`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.card_le_factorial`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.exists_other`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.no_singleton`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.empty`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.incidentPairs_card`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.incidentPairs_degree`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.mapped_incidentPairs_card`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.mem_mapped_pair_support`

### [InitialLinkReplacementRelabel](../Boltzmann/Molecule/Section10/InitialLinkReplacementRelabel.lean)

- `Boltzmann.Molecule.Section10.InitialLinkReplacement.neighbors_map_equiv`
- `Boltzmann.Molecule.Section10.InitialLinkReplacement.relabel`

### [InitialLinkReplacementSigma](../Boltzmann/Molecule/Section10/InitialLinkReplacementSigma.lean)

- `Boltzmann.Molecule.Section10.initialLinkSigmaPairs`
- `Boltzmann.Molecule.Section10.initialLinkSigmaNeighbors`
- `Boltzmann.Molecule.Section10.initialLinkSigmaReplacement`
- `Boltzmann.Molecule.Section10.initialLinkSigmaGraph`
- `Boltzmann.Molecule.Section10.initialLinkSigmaEdgeEquiv`
- `Boltzmann.Molecule.Section10.initialLinkSigmaGraphIso`
- `Boltzmann.Molecule.Section10.initialLinkSigmaGraph_isForest`
- `Boltzmann.Molecule.Section10.initialLinkSigmaReplacement_isForest`
- `Boltzmann.Molecule.Section10.initialLinkSigmaReplacement_sameComponent_iff`
- `Boltzmann.Molecule.Section10.initialLinkSigmaReplacement_product`

### [InitialLinkSmallness](../Boltzmann/Molecule/Section10/InitialLinkSmallness.lean)

- `Boltzmann.Molecule.Section10.InitialLinkSupportSmall`
- `Boltzmann.Molecule.Section10.exists_small_initialLinkSupport_of_log_bound`

### [InitialLinkTreeMajorant](../Boltzmann/Molecule/Section10/InitialLinkTreeMajorant.lean)

- `Boltzmann.Molecule.Section10.initialLinkCloseEdgeSet`
- `Boltzmann.Molecule.Section10.initialLinkCloseEdgeSet_adjacent_distance`
- `Boltzmann.Molecule.Section10.exists_initialLinkTree_majorant`

### [IntervalCarriers](../Boltzmann/Molecule/Section10/IntervalCarriers.lean)

- `Boltzmann.Molecule.LayerData.section10IntervalAtoms`
- `Boltzmann.Molecule.LayerData.mem_section10IntervalAtoms`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_eq_layer_union`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_empty`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_Icc`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_Ioo`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_Ioc`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_Ico`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_Iio`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_Iic`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_layer_convex`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_traversalIndex_ordConnected`

### [IntervalComponentUnions](../Boltzmann/Molecule/Section10/IntervalComponentUnions.lean)

- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_sameLine_connected`
- `Boltzmann.Molecule.LayerData.section10IntervalComponentUnion_sameLine_connected`
- `Boltzmann.Molecule.LayerData.section10IntervalComponentUnion_traversalIndex_ordConnected`
- `Boltzmann.Molecule.LayerData.section10IntervalComponentUnion_component_unique`
- `Boltzmann.Molecule.LayerData.section10IntervalComponentUnion_multigraph_component_unique`
- `Boltzmann.Molecule.LayerData.section10IntervalAtoms_component_unique`

### [Proposition101Molecule](../Boltzmann/Molecule/Section10/Proposition101Molecule.lean)

- `Boltzmann.Molecule.Section10.exists_initialLinkReplacementFactor_majorant`
- `Boltzmann.Molecule.Section10.initialLinkFactor_le_replacement_sum`
- `Boltzmann.Molecule.Section10.initialLinkFactor_le_replacement_sum_of_exactF_or_error`
- `Boltzmann.Molecule.Section10.exists_initialLinkNormalization_of_exactF_or_error`

### [Proposition101Uniform](../Boltzmann/Molecule/Section10/Proposition101Uniform.lean)

- `Boltzmann.Molecule.Section10.exists_uniform_proposition101_of_log_support_bound`

### [RegularClosedPrefixCycle](../Boltzmann/Molecule/Section10/RegularClosedPrefixCycle.lean)

- `Boltzmann.Molecule.LayerData.regularClosedPrefix_cycle_of_separated_line_connections`

### [RegularClosedPrefixPaths](../Boltzmann/Molecule/Section10/RegularClosedPrefixPaths.lean)

- `Boltzmann.Molecule.LayerData.regularClosedPrefixAtoms`
- `Boltzmann.Molecule.LayerData.mem_regularClosedPrefixAtoms`
- `Boltzmann.Molecule.LayerData.regularClosedPrefixAtoms_contains_layer`
- `Boltzmann.Molecule.LayerData.regularClosedPrefixAtoms_mono`
- `Boltzmann.Molecule.LayerData.regularClosedPrefixAtoms_top`
- `Boltzmann.Molecule.LayerData.regularClosedPrefix_sameLine_kept_connected`

### [Section11ClosedPrefixConsumers](../Boltzmann/Molecule/Section10/Section11ClosedPrefixConsumers.lean)

- `Boltzmann.Molecule.LabeledMolecule.section11ClosedPrefixInitialRemainder`
- `Boltzmann.Molecule.LabeledMolecule.section11_closedPrefix_crossings_eq_union`
- `Boltzmann.Molecule.LabeledMolecule.section11_closedPrefix_crossing_count_le`
- `Boltzmann.Molecule.LabeledMolecule.section11ClosedPrefixInitialRemainder_eq_empty`
- `Boltzmann.Molecule.LabeledMolecule.section11_closedPrefix_connectedCrossings_eq_of_empty`

### [Section11Consumers](../Boltzmann/Molecule/Section10/Section11Consumers.lean)

- `Boltzmann.Molecule.MoleculeData.section10_componentUnion_root_path`
- `Boltzmann.Molecule.MoleculeData.section10_componentUnion_component_root`
- `Boltzmann.Molecule.MoleculeData.section11_componentUnion_exceptional_card_le_connectedCrossings`

### [Section12Consumers](../Boltzmann/Molecule/Section10/Section12Consumers.lean)

- `Boltzmann.Molecule.LabeledMolecule.section12_noCTopFixedEnd_of_full`
- `Boltzmann.Molecule.LabeledMolecule.section12_upReach_invariants`
- `Boltzmann.Molecule.LabeledMolecule.section12_upStep_elementary_and_exclusions`
- `Boltzmann.Molecule.LabeledMolecule.section12_upTrace_four_count_le_one`
- `Boltzmann.Molecule.LabeledMolecule.section12_upTrace_four_count_eq_one`
