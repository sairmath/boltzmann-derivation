# Section 10 structural input: independent delivery review

Branch: `worker/section10-structural`. Baseline: `60b214e02988b1d21598705948347951c3d7afb5`.
Scope: 35 production modules and 204 explicitly named public declarations under `Boltzmann/Molecule/Section10/`.
Source: locked arXiv:2408.07818v3, printed pages 95--99, including Figures 18--19 and Footnote 11, read with Definitions 3.11, 3.13, 3.18--3.20 and Proposition 5.18 / (5.72). The PDF SHA-256 is `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

The implementation preserves the original atom, bond, particle-line and bottom-end carriers and uses `ExactIsFRepresentative` and its exact error analogue. It introduces no target structural package as an assumption and changes no core definition or existing cutting algorithm. The proved scope is A--D below; it is not an unconditional proof of all of Proposition 10.4.

## Milestone assessment

| Milestone | Proved scope | Boundary |
|---|---|---|
| A: Proposition 10.1 / Remark 10.2 | Actual initial-link normalization; preserved support and original component partition; literal new bottom pairs with degree one or two; pointwise and position-independent finite-sum majorants; factorial/logarithmic candidate bounds; uniform small-epsilon adapter | Positive epsilon at most one and the explicit support-size condition, or the stated logarithmic hypothesis yielding it. No Proposition 7.2 total enumeration or analytic absorption is claimed. |
| B: Definition 10.3 / Remark 10.5 | Physical-layer intervals and unions of their actual components; traversal convexity, unique intersected component and connection composition with equality distinguished | Original physical layers. No concrete Definition 12.8 refined-layer instantiation is claimed. |
| C: Proposition 10.4 | Regular structural clauses (3)--(9), using A's constructed replacement and the existing occurrence/root APIs | For error F, (3) and (5)--(8) hold through top; (9) and the proved recollision cap (4) are below top. Physical (2), quantitative (1), and the error-top cap implication remain outside this proof. |
| D: consumers | Existing Section 11 component count and connected-crossing carriers; existing Section 12 reachable-state, piece-shape and trace-count consumers | The precise interval, fullness, physical and execution inputs listed below remain explicit. No complete cutting algorithm or all-consumer closure is claimed. |

## Initial-link construction and quantitative inputs

`initialLinkFactor_le_replacement_sum_of_exactF_or_error` proves (10.1) for the existing original initial-link factor and the full candidate family. Exact clause C supplies the original bottom forest. `exists_initialLinkNormalization_of_exactF_or_error` gives ONE constructed candidate satisfying forestness, the original component partition, actual bottom-end degree and product majorization. The candidate chosen for the pointwise proof may depend on positions; the finite family in the sum depends only on the exact original support H0.

`InitialLinkReplacement` consists of loop-free sets of unordered pairs with degree one or two at every supported vertex. It includes empty support. Singleton support is excluded by actual original forest incidence, not assumed away. The constructed member is a path forest, obtained by deleting original far-branch edges, grouping the resulting close components and ordering their vertices consecutively inside each original tree. Separate old tree components remain separate. The full allowed family can also contain cycles, consistently with the printed degree condition.

Old links and new links retain distinct identity carriers. `initialLinkFactor_eq_exactSupport_product` transports the old product through the existing canonical pair equivalence. `initialLinkReplacementFactor_eq_support_product` transports the new product through actual original bottom endpoints. `initialLinkReplacementBottomPairs_support_iff` proves exact support in both directions; the endpoint injection, label and degree theorems prove nonduplication and literal incidence. No old/new endpoint-preserving edge or graph isomorphism is asserted.

The relaxed threshold is `epsilon^(1-upsilon)` and its far value remains the ORIGINAL `epsilon^upsilon`. Both factors retain the explicit equality convention. Original threshold-equality edges are retained exactly when their convention selects the near branch, so product accounting is pointwise. The strict finite-size triangle inequality puts internal replacement pairs strictly below the relaxed threshold, independently of their new equality convention.

| Quantitative interface | Exact dependence |
|---|---|
| `InitialLinkSupportSmall d epsilon n` | `epsilon * n < epsilon^(1-initialLinkUpsilon d)`, with `n = H0.card`. The majorants also require `0 < epsilon <= 1`. |
| `exists_uniform_proposition101_of_log_support_bound` | One threshold is chosen after fixing `d`, `constant`, `logPower`, before epsilon, molecule, normalized labeling, boundary choices and configuration. The input `H0.card <= constant * abs(log epsilon)^logPower` remains explicit. |
| `InitialLinkReplacement.card_le_factorial` | The complete position-independent family has cardinality at most `(3*n)!`; `card_le_pow` gives `n^(2*n)`. Empty support is included. |
| `initialLinkReplacement_card_le_log` | Requires `1 <= abs(log epsilon)`, `0 <= C`, and `H0.card <= rho <= abs(log epsilon)^C`; gives `abs(log epsilon)^(2*C*rho)`. |
| `initialLinkLabelSet_card_le_exactSizeCap` | Regular exact F supplies `H0.card <= sum_{k=1}^{ell} particleCap k * clusterCap k^2` through the existing complete raw-line bound; the corresponding factorial and power candidate estimates are proved. The conversion of those parameters to the intended logarithmic regime remains external. No error-top size cap is inferred. |

## Structural field dependencies

Abbreviations: `MD = Boltzmann.Molecule.MoleculeData`, `LM = Boltzmann.Molecule.LabeledMolecule`, `LD = Boltzmann.Molecule.LayerData`, `S10 = Boltzmann.Molecule.Section10`.

| Source field | Concrete API | Dependency and carrier |
|---|---|---|
| (3), genuine cycle structure | `LM.exactF_layerCycle_structure`; `LM.exactFError_layerCycle_structure`; `MD.ExactLayerBondCycle.cluster_anchor` and `.serial_at_O` | Exact all-layer auxiliary cluster multigraph forest and bundled well-formedness. An actual C-atom on the cycle anchors the exact cluster of every original cycle-bond owner, and both original cycle bonds at every O-atom are serial. Cyclic adjacency and distinct atom/bond identities are retained; parallel two-bond cycles are included. `exactLayerBondCycle_singleton_impossible` excludes literal loops by parent acyclicity. |
| (4), recollision cap | `MD.ExactIsFRepresentative.section10_cluster_recollision_le`; error counterpart `section10_cluster_recollision_le_below_top` | Existing `exactLayerClusterRecollisionNumber` on `ExactLayerCluster`, projected from exact clause A. Regular: all physical layers. Error: only `layer.val < parameters.ell`. |
| (5), all lines occur | `MD.section10_occurs_somewhere_of_exactF_or_error`; `LD.allParticleLinesHaveNonemptyLifespan_iff` | The existing named all-line lifespan field in exact membership, including atom-free lines. |
| (5), intersection and intermediate occurrence | Baseline `LD.lineOccursAt_atomLayer_of_atomOnLine` and `LD.lineOccursAt_of_between_atomLayers` in `AllParticleLineLifespanCoverage.lean` | Actual atom incidences and bundled `atomsWithinLifespans`; `mem_atomsAt` identifies a selected atom's layer. Intermediate endpoints are inclusive. |
| (6), adjacent and top roots | `MD.section10_roots_eq_adjacent_occurrences`; baseline `MD.exactLayerCrossingLineEquivAdjacentPair`, `LD.linesCrossingAt_top_eq_rootLines`, `MD.exactTopLayerCrossingLineEquivRootLine` | Literal raw-line set equalities and identity-preserving equivalences. Adjacent layers satisfy `layer.val + 1 = next.val`; no artificial top successor is introduced. Rewriting top root labels to a specified H uses the paper's separate `r(M)=H` hypothesis. |
| (6), zero convention | Baseline `initialLinkLabelSet_eq_iff`, `linesLabeledBy_initialLinkLabelSet` in `Boltzmann.Molecule`; `MD.Definition320ClauseDBottom` | H0 is exactly the original initial-link incident-label set. `r(M0)=H0` is the source convention, not a physical layer-zero atom set. |
| (7), component roots | `MD.section10_component_root_of_exactF_or_error`; `MD.section10_component_count_le_roots_of_exactF_or_error` | Common clause B, with the existing `exists_crossing_exactLayerComponentOfLine_eq` owner bridge and injection. The complete `ExactLayerComponent` quotient includes atom-free components. |
| (7), line alternative | `MD.section10_clauseB_of_exactF_or_error` | Its first conjunct applied to an occurring line is exactly the required connection-to-root or root-membership disjunction. Its second conjunct covers original atom/bond components. |
| (8), normalized bottom degree | `S10.exists_initialLinkNormalization_of_exactF_or_error`; `S10.initialLinkReplacementBottomPairs_degree` and `_support_iff` | A's constructed candidate, exact original support, actual line/end equivalence and physical labels. The lowest layer equals one from membership. |
| (9), closed-prefix alternative | `LM.exactF_closedPrefix_connection_alternative_replacement`; error analogue; original-link versions without `_replacement` | Common B plus all-layer regular D or below-top error D. The initial-link branch transfers pointwise by exact bottom support. Regular top is included; error requires `upper.val < ell`. |

`LD.regularClosedPrefixAtoms_top` identifies the top closed prefix with the complete original atom finset. The cycle alternative in (9) uses an actual erased bond and a path avoiding it, justified by layer separation and distinct line ownership. A repeated endpoint alone is not treated as a cycle. The cycle theorem in (3) is stated through literal bond owners, an actual C-anchor and O-seriality; it does not additionally construct a separate C-skeleton edge bijection or rank-to-cycle enumeration.

## Actual consumer instantiations

| Adapter | Existing consumer / fields discharged | Remaining inputs |
|---|---|---|
| `MD.section11_componentUnion_exceptional_card_le_connectedCrossings` | Calls `LD.toyExceptionalComponents_card_le_connectedCrossings`. Exact B supplies component root coverage through `section10_componentUnion_root_path`; interval-component convexity proves that a line meets at most one selected component. | Exact regular/error membership; order-connected physical interval with its stated closed upper endpoint and bound; chosen union of whole components. Valid at error top. Its induced atom/bond components are not identified with the complete temporal line-component quotient. |
| `LM.section11_closedPrefix_crossings_eq_union`, `_crossing_count_le`, `_connectedCrossings_eq_of_empty` | Uses the existing `toyConnectedCrossings` carrier and Definition 3.19 bridge. C(9) proves coverage with the actual initial-link remainder; empty H0 removes that remainder. | Regular membership at every upper layer, or error membership below top. Carrier equality with connected crossings alone additionally requires empty actual H0. The general bound permits overlap between the two covering sets. |
| `LM.section12_upReach_invariants`; `_upStep_elementary_and_exclusions` | Calls existing `monoProperty_upReaches` and `Prop122` piece theorems. Bundled paths, acyclicity and port arities, plus fullness, discharge regularity, no C-top fixed ends and initial invariants/monotonicity. | Fullness and actual reachability. Piece conclusions additionally require physical `NoTwoOvSegments`, an actual step and a nonempty cut. |
| `LM.section12_upTrace_four_count_le_one`; `_eq_one` | Calls existing `upTrace_count_le_one` and `upTrace_count_eq_one_of_isFull`, with bundled structural and initial-state inputs discharged. | Fullness, actual ov-connectedness and an actual trace. Equality additionally requires nonempty original atoms and a completed trace. No physical no-two input is needed for these counting theorems. |

The Section 11 theorem is a direct Exact-F consumer instantiation. Section 12 applies more generally to bundled full molecules; fullness is not derived here from arbitrary exact membership. These adapters do not construct a step or terminating trace, prove Proposition 12.2(3)--(4), instantiate absent refined-layer interfaces, or complete the Section 11/12 cutting algorithms.

## Remaining source and external boundaries

1. **Error top recollision cap.** `ExactIsFErrorRepresentative` retains exact clause A only below top. `ExactDefinition320TopErrorClauseA` bounds and saturates component cluster counts but supplies no per-cluster recollision cap. The implication to the top cap is unproved here. Printed page 97 asserts unchanged (4) and describes (1a)--(1d) as unchanged except (1d), whereas Definition 3.20(2), page 32, replaces top (1a). This precise source discrepancy is retained; the membership predicate is not strengthened.
2. **All-line lifespan.** `AllParticleLinesHaveNonemptyLifespan` is an inherited explicit field of exact membership. Occurrence for atom-free lines is not derived from raw local well-formedness alone.
3. **Physical and quantitative inputs.** Arbitrary exact membership is not proved to imply `NoTwoOvSegments`. The physical scope of Footnote 11 is preserved. The regular H0 parameter-cap bound and candidate counts do not prove Proposition 10.4(1), Proposition 7.2 total enumeration, or analytic absorption.
4. **Unclaimed extensions.** Concrete refined layers, full cutting algorithms, and Section 9/Definition 9.4 analytic transport under replacing links remain outside this structural delivery. Preserving old components does not assert equality of old and new edge identities or adjacency.

## Registration and verification

The independent census and registry comparison agree on all 35 modules and 204 explicit public declarations, including the two named instances. Both registries add exactly those names once relative to the stated baseline: `blueprint/lean_decls` increases from 20,412 to 20,616, and `scripts/AxiomAudit.lean` from 18,259 to 18,463 axiom commands. No missing, extra, duplicate or private entries were found; removing the added lines restores both baseline files byte-for-byte. The final split is ForestMajorant 3, PhysicalFactor 5, Proposition101Molecule 4, and Proposition101Uniform 1. Compiler-generated structure projections are outside the explicit-declaration inventory, which is listed in `WORKER_SECTION10_STRUCTURAL_STATUS.md`.

All 35 new production modules and the total import entry passed strict
compilation with trust zero, warnings as errors, autoImplicit false and
default resources. Complete `scripts/verify.sh` passed all ten gates,
including the 18,463-declaration global axiom audit. The separate audit of
all 204 new public declarations also passed; only `propext`,
`Classical.choice` and `Quot.sound` occur. Exact process exits, log hashes
and scope are recorded in the worker status. No merge or push was performed.
See [the worker status](WORKER_SECTION10_STRUCTURAL_STATUS.md) for the
verification receipts and complete public inventory.
