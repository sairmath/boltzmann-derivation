# Chapter 5: complete finite-source transport and actual weighted fibers

> **Completion audit update (2026-09-27).** Full coverage of the original target carrier and the corresponding complete target sum were subsequently proved in `Equation587OriginalTargetCoverage.lean` and `Equation587OriginalCompleteTargetSum.lean`. The historical noncoverage limitation below is superseded; evaluation of each full weighted fiber is still open. See [current completion and reuse status](CHAPTER45_COMPLETION_AND_REUSE_STATUS.md).

The complete original finite source sum now agrees almost everywhere on
the original H volume with the sum of its actual canonical-cut weights.
Both sums retain one contribution for every original class/subset/forest
choice. Grouping by the actual glued output gives an exact finite sum of
the full weighted fibers, and the same conull set transports all those
fibers to their canonical-cut contributions. No inner fiber sum is replaced
by a single target term.

[Equation587OriginalClassDeletion](../Boltzmann/HardSphere/Equation587OriginalClassDeletion.lean)
constructs a genuine complete O-deletion for any original exact-F
representative from the supplied deletion on the selected member of its
original quotient class. The actual molecule isomorphism and the proved
local deletion criterion justify this construction. The module also proves
that existence of the classwise family is equivalent to the absence of a
fixed end incident to an O-atom on EVERY original representative. Therefore
changing the representative section cannot create or remove this obligation.
These are conditional constructions and an exact existence criterion;
automatic existence on the unrestricted original domain is not asserted.

[Equation587OriginalRecursiveCanonicalWeight](../Boltzmann/HardSphere/Equation587OriginalRecursiveCanonicalWeight.lean)
uses this construction to supply all canonical-cut deletions from the SAME
original classwise family. A second independent deletion family is no
longer a premise. The actual independent cut has the proved same glued
root-fiber value. The complete weight comparison keeps the actual initial
forest and transports each original edgewise boundary convention. Combining
the accepted canonical-cut comparison with the [original weight readback](CHAPTER5_ORIGINAL_RECURSIVE_REALIZATION_PROGRESS.md)
and finiteness of the original source choices produces ONE H-volume conull
set for every choice at once. Finite summation then proves the whole
`sourceSum`/`canonicalSum` almost-everywhere equality.

[Equation587OriginalWeightedFibers](../Boltzmann/HardSphere/Equation587OriginalWeightedFibers.lean)
defines the finite image of the actual `glued` map and each fiber as the
finset of ALL original source choices with that output. `fiberWeight` sums
their original full recursive weights with coefficient one each.
`sourceSum_eq_sum_fibers` proves pointwise equality with the original source
sum by finite grouping. `canonicalFiberWeight` retains the same source
indices and sums their own canonical-cut weights. The finite-source conull
set proves all fiber comparisons simultaneously, even without a finite or
countable full target carrier. The resulting
`ae_sourceSum_canonicalFibers` theorem is the full source sum expressed as
the sum of these full canonical weighted fibers.

The finite output image is not asserted to exhaust the target root-fiber
carrier. No equality between different canonical weights within one fiber,
singleton fiber, cancellation, vanishing term, integrability, or unit target
coefficient is assumed or inferred. Full recursive change-of-section
reindexing and its weight law remain open. The actual total contribution
of each fiber still has to be identified with the printed target term,
together with target coverage, before equation (5.88) follows. The original
classes, endpoint conventions, source conditions and coefficients are
unchanged.

All three modules pass the strict frontend with `--trust=0`,
`warningAsError=true`, `autoImplicit=false` and default resources:

| Module | Evidence | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| Equation587OriginalClassDeletion | ch5-original-class-deletion01 | 19.490 | b443e446bfe28329345fc93709f6f9a9c7eb024d53629de3e8dc9119ee9e45dd |
| Equation587OriginalRecursiveCanonicalWeight | ch5-original-recursive-canonical01 | 20.725 | 46698f83cacf83bf5ad78b4a44f503160ba5f15b8911633e2098923c5adf3dcf |
| Equation587OriginalWeightedFibers | ch5-original-weighted-fibers02 | 17.288 | c44e85d567c2c53c203151eb4c5901632ea27ee61eff576fc264f8047564d890 |

The 17 public declarations and all three modules are registered in the
central declaration, axiom and import lists. Frozen sources and receipts
are in `tmp/CHAPTER5_ORIGINAL_WEIGHTED_FIBERS_BATCH`. The integration
reviewer owns full-project verification and publication.

The combined `ch5-original-weighted-fibers-axioms01` audit passes in
17.106 seconds. All 17 public declarations use only `propext`,
`Classical.choice` and `Quot.sound`; every registration is unique.
Documentation links pass (964 files, 6896 local links), and
`git diff --check` passes. No new axioms, `sorry`, resource increases or
linter suppressions were added.
