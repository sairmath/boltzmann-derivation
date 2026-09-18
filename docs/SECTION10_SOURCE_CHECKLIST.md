# Section 10: sentence-level source checklist

This checklist covers all of Section 10, printed pages 95--99 of the locked
arXiv:2408.07818v3 paper. The complete text, Figures 18--19 and Footnote 11
were reread for this delivery. The PDF SHA-256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The preceding Section 9 proof on page 95 and Section 11 beginning on page 99
are context, not additional Section 10 claims.

The scope is the internal structural argument, with upstream source and
execution inputs stated explicitly. A theorem about a genuine regular
physical realization is not a theorem asserting existence of such a
realization for every combinatorial representative. Likewise, a theorem
about the existing cut-state decoration is not a construction of a new
standalone general O-molecule. See the separate
[continuation report](SECTION10_CONTINUATION.md) for exact premises,
verification receipts and the complete declaration inventory.

## Initial-link normalization

| Source obligation | Actual result and interface |
|---|---|
| Original links and exactly their supported lines H0 | The canonical Equation 5.71 forest is constructed from original raw link identities; actual labels, lines and bottom ends are transported bijectively. `initialLinkLabelSet_card_eq_initialLinkParticleNumber` also identifies its cardinality with the original molecule count. |
| Position-independent sum in (10.1) | `initialLinkFactor_le_replacement_sum_of_exactF_or_error` sums over the complete finite type `InitialLinkReplacement`, including every allowed degree-two cycle. The family does not depend on positions or the chosen path witness. |
| Relaxed factor (10.2) | `initialLinkRelaxedFactor` uses the new threshold and the original far value. Original and replacement equality conventions are independent; the boundary-safe inequalities hold for both choices. |
| Deleting far edges in each old tree | `initialLinkForest_deleted_edge_component_count` gives the exact component increment. The old product equals the far factor raised to the literal number of deleted edges. Isolated vertices are retained. |
| Triangle estimate inside each close component | `initialLinkCloseComponent_distance_le_card` proves the estimate by shortening a genuine graph walk. The needed strict scalar inequality is `InitialLinkSupportSmall`. |
| Consecutive component enumeration and new links | Actual grouped enumerations and step-to-unordered-pair injectivity construct the path in each original tree. `initialLinkOriginalComponentPaths_sameComponent_iff` preserves the original component partition. No old/new endpoint-preserving edge isomorphism is claimed. |
| Product inequality on original physical coordinates | `exists_initialLinkNormalization_of_exactF_or_error` combines the actual supported forest, physical product transport, full replacement family and actual new bottom endpoints. |
| Empty and singleton support | Empty support has the unique empty candidate. Singleton support is excluded by the original loop-free full-support forest, rather than assumed away. |
| Uniform small epsilon | `exists_uniform_proposition101_realScale` derives one epsilon threshold before all admissible regular molecules, labels, boundary choices and positions. It uses the proved original H0/rho/log bounds. The separate natural-cap endpoint is retained. |
| Remark 10.2(i): number of choices | The full allowed family has cardinality at most `(3 * card H0)!`. `initialLinkReplacement_card_le_log_of_realScale` gives the logarithmic estimate using actual rho. |
| Remark 10.2(ii), and absorbing the count | Application of Proposition 7.2's total enumeration bound and Section 9's analytic power gain is external. The weaker relaxed threshold is preserved exactly for those consumers. |

The finite-support proof applies to either exact family. Deriving its
quantitative hypothesis from the bare error family requires the missing
upstream top data described below. No arbitrary-epsilon normalization is
claimed.

## Layer intervals and Proposition 10.4

| Source obligation | Actual result and interface |
|---|---|
| Definition 10.3, original layers | `section10IntervalAtoms_eq_layer_union` proves the literal union. Icc, Ioo, Ioc, Ico, Iio and Iic agree with existing selected, middle, connection and closed-prefix carriers, including empty intervals. |
| 10.4(1), regular atom and line counts | `proposition104_realScale_size` and `proposition104_realScale_total_size` prove the logarithmic bounds from the real recurrence and source clauses. Only the size argument is used; the entire Proposition 7.2 enumeration is not required. |
| 10.4(2), physical nonrepetition in Euclidean space | `AssociatedTopologicalReduction.noTwoOvSegments_of_regularContact` proves the actual geometric statement. Regularity is derived uniformly outside the proved original-bottom null set. Violating molecules have zero actual regular associated measure, via the existing bottom pushforward. |
| 10.4(3), cycles formed by same-cluster ov-segments | `exactF_or_error_layerCycle_ovSegment_partition` partitions the literal original cycle edges into whole, pairwise disjoint maximal ov-segments. The actual ordered blocks have C endpoints in one exact cluster and give distinct existing skeleton bonds. O-seriality and error top are included. |
| 10.4(4), cluster recollision cap | `ExactIsFRepresentative.section10_cluster_recollision_le` reads the original regular clause. The error analogue holds below top; the source-generated top transport is described separately below. |
| 10.4(5), occurrence | `section10_occurs_somewhere_of_exactF_or_error` includes every original line. `lineOccursAt_atomLayer_of_atomOnLine` and `lineOccursAt_of_between_atomLayers` derive the other two sentences, including closed endpoints. Empty lines keep their original lifespan conventions. |
| 10.4(6), roots | `linesCrossingAt_top_eq_rootLines` and the exact top crossing/root carrier equivalence preserve original line identities; applying the same labels image gives the stated H. `section10_roots_eq_adjacent_occurrences` proves the literal intersection at adjacent layers. The auxiliary level-zero root set is the original H0 support, not a fabricated physical layer zero. |
| 10.4(7), components and root connections | `section10_component_root_of_exactF_or_error` includes complete exact components, including atom-free ones. The first projection of `section10_clauseB_of_exactF_or_error` is the exact occurring-line connected-or-root conclusion, with genuine original-atom paths. |
| 10.4(8), new bottom degree | `initialLinkReplacementBottomPairs_degree` and `initialLinkReplacementBottomPairs_support_iff` give degree one or two on exactly the original supported bottom ends, for the same candidates used in (10.1). |
| 10.4(9), nonempty initial links and regular top | `exactF_closedPrefix_connection_alternative_replacement` proves the distinct-root, genuine-cycle or actual new-bottom-link alternatives on the closed prefix, including top. A cycle is constructed using a distinct bond and an avoiding path, not merely a repeated endpoint. |
| 10.4(9), error family | `exactFError_closedPrefix_connection_alternative_replacement` keeps precisely the strict below-top restriction. It permits nonempty initial-link support. |
| Remark 10.5, original layers | Traversal-index order convexity, component-union convexity, unique intersected component and connection composition are proved on actual atoms and bonds. Equality and distinct-line cases are separate; no reflexive connection is silently substituted for Definition 3.19. |
| Definition 10.3 / Remark 10.5, refined or thin layers | The generic same-line composition interface is available. Instantiating it for the actual Definition 12.8 layer construction is a Section 12 dependency and is deferred. |

The real-scale exponent is displayed explicitly in the continuation report.
A preselected `Cstar` must dominate that exponent; positivity alone is not
sufficient. Footnote 11 is respected: no torus assertion is made.

## Cutting conventions at the end of the section

Remark 10.6 is checked against the existing Section 8 `portForm` rule, not
against an arbitrary induced atom graph. Breaking one maximal ov-segment
removes every bond on it from the fixed remainder. At each remaining O-atom,
the bottom serial partner supplies a fixed end even when the inspected port
is the free top half. The Section 10 proofs identify surviving bond ports
and components using their original identities. Full residual components
are original full components; newly created components have a fixed port.
Original empty ends all belong to the free output, by the established
original-edge equivalence; the fixed output has no empty-end components.
The boundary of the standalone cut realization is recorded in the
continuation report.

Remark 10.7 uses the existing execution relations. Reachable remaining sets
are nested and removed atoms stay absent. Actual recorded cuts are pairwise
disjoint from a state satisfying the existing `UpInvariant`. The recursive
actual molecule executor has a proved equivalence
between its final atom carrier and the original atoms outside all requested
cuts. Empty carriers, empty sequences and overlapping requests are included.
Degree tests continue to use the current remainder; no degree equality
between free and fixed boundary decorations is asserted.

## Upstream obligations deliberately deferred

1. The actual multi-layer error reconstruction and its top-piece/cut
   isomorphism in Section 5. Definition 5.7 error pieces retain cluster
   caps, and this delivery transports those caps exactly, including the
   concrete retained/re-rooted Case 2 output. Bare
   `ExactIsFErrorRepresentative` replaces the top regular clause and does
   not provide these caps or a top root-count bound. Thus unrestricted
   error 10.4(1) and top 10.4(4) are not claimed from bare membership.
2. Proposition 7.2 total counting/absorption and the Section 9 analytic
   gain estimates. Their Section 10 combinatorial inputs are proved.
3. The complete general O-molecule standalone cutting realization and
   arbitrary future Section 11--13 algorithm executions. Existing cut-state
   structural consequences are proved; missing executions are not assumed
   to exist.
4. Definition 12.8's actual refined/thin-layer construction and its
   line-order compatibility.

The Section 11/12 adapters consume the proved structural conclusions.
In particular the physical and measure adapters remove the former separate
`NoTwoOvSegments` hypothesis. They retain actual execution, fullness where
used, and the displayed original physical/source parameters. No target
structural conclusion has been repackaged as a new input.
