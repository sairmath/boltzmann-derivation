# Chapter 5: original class sections and finite recursive source choices

The source-index work now starts directly from the EXISTING Definition-5.11
class quotients. One layer retains each original class and every actual
previous-line subset satisfying the original root-descent condition.
Different representative sections have a proved actual one-layer index
bijection. Iterating the dependent choices down to the literal initial
forest gives a proved finite source carrier and an explicit finite sum of
its genuine nested mixed weights with coefficient one per source choice.
This does not yet prove full recursive section independence or evaluate
any glued source-class fiber.

[Equation587OriginalClassSections](../Boltzmann/HardSphere/Equation587OriginalClassSections.lean)
defines a representative section only by choosing a member of each original
class and proving that its quotient class is the one requested. The usual
quotient representative supplies such a section. An exact equivalence
identifies the line-subset carrier with the literal class/Hprev carrier,
including both Hprev-subset and root-descent conditions. No new quotient
or constraint on fixed/free endpoints or inherited label kernels appears.
Original class finiteness and finite physical line sets prove this entire
one-step index finite.

For two sections, actual Definition-3.3 molecule isomorphisms follow from
the proved equality of the original quotient classes. The selected subsets
are transported through their actual line maps. Connectivity, root descent,
and the inverse subset image are proved directly. The resulting bijection
retains each original Definition-5.11 class literally. The corresponding
numerical Hprev carrier can change; it is not asserted to stay fixed.

[Equation587OriginalRecursiveChoices](../Boltzmann/HardSphere/Equation587OriginalRecursiveChoices.lean)
uses the original absolute-layer cap pair. A positive layer consists of
one such class/subset choice and a lower choice rooted on its ACTUAL incoming
label image. At zero it selects the literal full-support forest. The original
complete realization of that forest on the first selected molecule is kept
as a source condition. Induction proves the whole dependent carrier finite,
including the forest leaf and this condition, without using finiteness of
a glued target or a forward-map hypothesis.

The `weight` definition uses the same original mixed source step, supplied
actual complete deletion, one-particle factor at the original time, original
nonroot volume and epsilon factor. Its joint prior is the entire lower
nested weight. At zero it uses the actual forest density and original
edgewise boundary convention. The `sourceSum` definition sums these weights
over the finite source carrier with coefficient ONE for each choice; no
fiber factor is discarded. Deletion and boundary families are supplied data,
not an assumed equality, summability law or support-zero condition. The real
integrals retain their existing Bochner totalization.

The complete [representative-term transport](CHAPTER5_TERMINAL_ANCHORED_NESTED_PROGRESS.md)
is already accepted and is not repeated here. The next connection must build
its genuine regular sequence and original forest from each recursive choice
and identify the recursive weight with the corresponding established nested
weight. One-layer section reindexing alone does not identify the lower class
choices on changed incoming root carriers. Full recursive section reindexing
and its weight law, the actual forward map on these source choices, and the
full weighted contribution of its genuine fibers remain unproved. No unit
fiber cardinality, bijection with target classes, or equation (5.88) is
asserted. The original classes, conditions and coefficients remain intact.

Both modules pass the strict frontend with `--trust=0`,
`warningAsError=true`, `autoImplicit=false`, and default resources:

| Module | Evidence | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| Equation587OriginalClassSections | ch5-original-class-sections02 | 24.467 | 51c7dd286379c4c1ec721f758f410f2ff6f86313eb7c9aef9462eaf5887d0b49 |
| Equation587OriginalRecursiveChoices | ch5-original-recursive-choices01 | 40.398 | 6b4c2e5338383be193dad52e6681cc83de1c9a9ff7f2e2f12e1e7b35dbc76bd2 |

The 22 public declarations include the representative-section structure and
are registered exactly once. Frozen sources and evidence are in
`tmp/CHAPTER5_ORIGINAL_RECURSIVE_CHOICES_BATCH`. The integration reviewer owns
full-project verification and publication; the author does not duplicate it.

The combined `ch5-original-recursive-axioms01` audit passes in 39.504 seconds;
all 22 public declarations use only `propext`, `Classical.choice` and
`Quot.sound`. Documentation links pass (962 files, 6889 local links), and
`git diff --check` passes. No new axioms, `sorry`, resource increases or
linter suppressions were added.
