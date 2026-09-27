# Chapter 5: full original recursive source-choice equivalence

The entire original `SourceChoice` carrier now has a constructed equivalence
between arbitrary representative sections and specified terminal-root
correspondences. In particular, any two sections give bijective full source
carriers on the SAME literal terminal H. Every original class/subset choice
and the complete bottom-forest realization condition are retained. The
corresponding weight and glued-output transport laws remain separate.

[Equation587OriginalChoiceNaturality](../Boltzmann/HardSphere/Equation587OriginalChoiceNaturality.lean)
recovers the actual complete molecule-data isomorphism behind the accepted
[root/class/subset map](CHAPTER5_ORIGINAL_ROOT_RELABELING_PROGRESS.md).
Dependent class casts are transported explicitly, and the target selected
lines are proved to be exactly the image of the original selected lines
under this isomorphism. No independent subset is chosen.

The same isomorphism defines an injective label correspondence on ALL
physical source lines. A finite extension supplies an ambient permutation
that realizes precisely this correspondence, with a proved value on every
source physical label. Its image of the incoming label set is exactly the
target incoming set. The induced `choicePreviousEquiv` therefore follows
the actual selected physical lines and the same upper molecule isomorphism.
The ambient extension is used on the arbitrary-root exact-F carrier; no
claim that it preserves an ambient interval `[1,N]` is made.

Complete initial-link-pair naturality then identifies the target pair
finset with the ambient image of the original pair finset. The actual
renamed forest has the corresponding image of its own complete pair
finset. Injectivity of the unordered-pair map proves
`choice_forest_realizes_iff`, preserving AND reflecting full realization.
Neither direction is a premise, and matching only support or counts would
not suffice for this argument.

[Equation587OriginalTreeRelabeling](../Boltzmann/HardSphere/Equation587OriginalTreeRelabeling.lean)
first proves that actual unordered-pair relabeling is a bijection on full
literal forest carriers, including the forest and full-support conditions.
Its `treeEquiv` then iterates the original upper class/subset bijection and
the actual induced incoming-root correspondence by dependent Sigma
equivalences. The zero-layer case is precisely that forest bijection.
The upper class is proved to be the original root-class image. Induction
using the complete pair theorem proves `treeEquiv_realizesFirst_iff` at
every depth. Restriction through this proved iff constructs
`sourceChoiceEquiv`; `sectionSourceChoiceEquiv` specializes to the same
literal terminal root set with its identity root correspondence.

Thus complete recursive SOURCE-CARRIER reindexing and bottom-forest
realization transport are proved. The theorem does not assert invariance
of the nested weight under this reindexing, the glued output under the
actual terminal-root identity, or the unit weighted contribution of a
glued fiber. Original boundary conventions still require their actual
edgewise transport in the weight proof. Existence of the unrestricted
original deletion family, target coverage and the remaining equation-(5.88)
fiber identity stay open. There is no new quotient, Full/consumed-free
restriction, coefficient change, or automatic vanishing claim.

Both modules pass the strict frontend with `--trust=0`,
`warningAsError=true`, `autoImplicit=false` and default resources:

| Module | Evidence | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| Equation587OriginalChoiceNaturality | ch5-original-choice-naturality03 | 18.031 | 6988d80e77c039ba70b7cd8815035d9370b39188d97e66e53ef89ed6c3847f46 |
| Equation587OriginalTreeRelabeling | ch5-original-tree-relabel03 | 17.444 | 3c3d9964783ffb538cae76ff74d06f1cf8cf6e74abe1aeeb633e0e72ec06949a |

The 14 public declarations and both modules are registered in the central
declaration, axiom and import lists. Frozen sources and receipts are in
`tmp/CHAPTER5_ORIGINAL_SOURCE_CHOICE_EQUIV_BATCH`. The integration reviewer
owns full-project verification and publication.

The combined `ch5-original-source-choice-equiv-axioms01` audit passes in
31.517 seconds. All 14 public declarations use only `propext`,
`Classical.choice` and `Quot.sound`, and every registration is unique.
Documentation links pass (966 files, 6901 local links), and
`git diff --check` passes. No new axioms, `sorry`, resource increases or
linter suppressions were added.
