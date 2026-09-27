# Chapter 5: complete original recursive weight reindexing

The full [original source-choice equivalence](CHAPTER5_ORIGINAL_SOURCE_CHOICE_EQUIV_PROGRESS.md)
now transports the EXISTING complete recursive mixed weight almost
everywhere, with the original forest's edgewise boundary conventions
transported through the actual forest edge map. The resulting finite
reindexing theorem compares the whole original `sourceSum` to a sum over
the whole new original source carrier, with coefficient one for every
choice. The new section's deletion family is constructed from the same
supplied original family.

[Equation587OriginalChoiceCoordinates](../Boltzmann/HardSphere/Equation587OriginalChoiceCoordinates.lean)
proves that the complete chosen molecule isomorphism and its full physical
label permutation restrict on current roots to the specified root
correspondence. Dependent class casts preserve those physical labels.
The actual label-coordinate pullback is defined, and its preservation of
the original product volume is proved.

[Equation587OriginalChoiceWeight](../Boltzmann/HardSphere/Equation587OriginalChoiceWeight.lean)
connects the actual incoming-root map to the existing marked-coordinate
relabeling theorem and the current-root map to the original root-line
configuration. The same physical mixed source step commutes pointwise
with this relabeling. Actual complete molecule isomorphism naturality then
gives one target-root conull set covering ALL one-particle factors and ALL
complete prior functions. Both actual deletion choices, the epsilon factor
and the original nonroot volume remain in this statement. There is no
C-only restriction, new integrability premise or weight-equality oracle.

[Equation587OriginalTreeBoundaryWeight](../Boltzmann/HardSphere/Equation587OriginalTreeBoundaryWeight.lean)
reads the actual leaf roots and forest. `transportBoundary` follows the
same recursive class/subset maps and the actual forest edge equivalence,
carrying each original edge convention to its corresponding edge.
`localWeight` exposes that convention as a direct argument to the SAME
original recursive mixed formula. Its pointwise `localWeight_readback`
identifies it with the existing `weight` for every supplied original
boundary family. `replaceLeafBoundary` stores a specified convention at
the actual queried leaf in a complete family; its reader equality is
proved, not supplied as a premise.

[Equation587OriginalRecursiveWeightNaturality](../Boltzmann/HardSphere/Equation587OriginalRecursiveWeightNaturality.lean)
proves the full induction. The bottom case transports the original forest
density, including the full H0 tensor and every edge factor. Each positive
step propagates almost-everywhere equality of the ENTIRE lower integral
through the original mixed operator, then applies actual step naturality.
The one-particle factor stays at the original absolute time. Thus
`ae_localWeight_transport` covers complete nested weights at every depth.
The exact readback on both sides yields `ae_weight_transport` for the
EXISTING original `weight`, and `ae_weight_section` specializes to the full
original `SourceChoice` equivalence on the same literal terminal H.

`reindexedSourceSum` sums over the entire new section's original source
carrier. Each new index receives the actual transported convention from
its unique original preimage under the proved source-choice equivalence.
Finiteness gives one conull set for all source choices; the exact finite
index bijection then proves `ae_sourceSum_reindex`. Every original
class/subset/forest choice and coefficient one is retained. This is not
an assertion that an arbitrary untransported global boundary family is
label invariant: the queried target conventions are explicitly constructed
through the actual edge maps. Entries at other leaves are irrelevant to
the particular tree's original recursive weight, as proved by readback.
The subsequent [contact-null boundary independence](CHAPTER5_ORIGINAL_FIXED_BOUNDARY_PROGRESS.md)
derives AE comparisons for arbitrary specified fixed families on both sides;
that extension uses a new null-event argument, not pointwise invariance.

`sectionDeletions` constructs every target representative's actual deletion
from the supplied original family on the EXISTING class quotients. The
final `ae_sourceSum_reindex_fromOriginalFamily` therefore introduces no
second independent deletion-family premise. Existence of the original
family on the unrestricted domain is still not asserted.

Complete recursive carrier, forest-realization, edge-boundary and nested
weight reindexing are now proved in the scopes above. The subsequent
[actual glued-output and complete fiber transport](CHAPTER5_ORIGINAL_GLUED_NATURALITY_PROGRESS.md)
proves the genuine output law under this map.
[Faithful original target coverage](CHAPTER5_ORIGINAL_TARGET_COVERAGE_PROGRESS.md)
now follows from actual cuts and source encoding. The total weighted
contribution of each genuine glued fiber still has to be evaluated before
the unit-coefficient target sum in (5.88) follows.
No new quotient, Full/consumed-free restriction, changed original
coefficient, vanishing term or family-existence claim is introduced.

All four modules pass the strict frontend with `--trust=0`,
`warningAsError=true`, `autoImplicit=false` and default resources:

| Module | Evidence | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| Equation587OriginalChoiceCoordinates | ch5-original-choice-coordinates02 | 26.831 | a5947b3ee4381b50236e681149ff86b0dcd7338bf6340d30785d7d58943eb789 |
| Equation587OriginalChoiceWeight | ch5-original-choice-weight03 | 16.079 | e42bacd592ad30b243877cf34db8075dedf8c025f3d9c9299acc5b93f70272b6 |
| Equation587OriginalTreeBoundaryWeight | ch5-original-tree-boundary03 | 16.269 | da3457e9d5a5aa5b0725b000a6aab5471435dfc2992addea5739d95b4971d5d9 |
| Equation587OriginalRecursiveWeightNaturality | ch5-original-recursive-weight-naturality02 | 21.323 | 343839e644a5f3fe056047f94042e4d56f2ea88db9fab52ebc896fb4d565b086 |

All 21 public declarations and four modules are registered centrally.
Frozen source and evidence are in
`tmp/CHAPTER5_ORIGINAL_RECURSIVE_WEIGHT_NATURALITY_BATCH`. The integration
reviewer owns full-project verification and publication.

The complete `ch5-original-recursive-weight-naturality-axioms01` audit
passes in 42.015 seconds. All 21 public declarations use only `propext`,
`Classical.choice` and `Quot.sound`, and every registration is unique.
Documentation links pass (967 files, 6906 local links), and
`git diff --check` passes. No new axioms, `sorry`, resource increases or
linter suppressions were added.
