# Chapter 5: actual realization and weight of original recursive choices

Every finite original recursive source choice now determines its actual
regular representative sequence, its original initial forest, and an
exact-F glued root-fiber value. Its recursive mixed weight is proved equal
pointwise on the original terminal H to the established complete nested
weight of that sequence, using the same supplied deletions and boundary
conventions.

[Equation587OriginalRecursiveRealization](../Boltzmann/HardSphere/Equation587OriginalRecursiveRealization.lean)
reads each boundary and selected molecule directly from the dependent tree
defined in [the original recursive carrier](CHAPTER5_ORIGINAL_RECURSIVE_CHOICES_PROGRESS.md).
Induction derives exact-F qualification, the original root-descent condition,
and the terminal root identity. The forest is the original leaf, and its
full first-piece realization follows from the original source condition.
The `glued` map uses the accepted terminal anchoring construction and the
original terminal cap. These structural constructions require no deletion
family and introduce no quotient or restriction on source choices.

The `deletions` and `boundary` functions read the actual supplied data at
each selected piece and at the original forest leaf. A prefix comparison
proves that appending a higher layer leaves every lower nested weight
unchanged. A second induction identifies every such prefix with the existing
`iteratedSourceWeight`, including its joint prior, original forest density,
one-particle factor, epsilon factor and nonroot volume. The public
`weight_readback` theorem specializes this equality to the original terminal
H. Thus the accepted [complete representative-term transport](CHAPTER5_TERMINAL_ANCHORED_NESTED_PROGRESS.md)
now applies to the weight of each actual original recursive choice.

The supplied deletion family still ranges over all original classes. Its
existence is not proved by this module. Existing well-formed-data results
identify complete O-deletion existence exactly with the absence of a fixed
end incident to an O-atom; exact-F membership alone is not used to discharge
that condition. No source term is assigned zero because a deletion is absent.
Full recursive change-of-section reindexing and its weight law remain open,
as does the total weighted contribution of each actual glued fiber. The
construction does not assert equation (5.88), target coverage, injectivity,
or a unit fiber coefficient.

The strict frontend check `ch5-original-recursive-realization11` passes in
23.050 seconds with `--trust=0`, `warningAsError=true`, `autoImplicit=false`
and default resources. The source SHA-256 is
`958f47cca023186f876c40579105c75866c504e3e989cea9ac689cf3ff67e626`.
The seven public declarations are registered exactly once in the umbrella
import, blueprint declaration list and central axiom audit. Frozen source
and receipts are in `tmp/CHAPTER5_ORIGINAL_RECURSIVE_REALIZATION_BATCH`.
Full-project verification and publication remain with the integration
reviewer.

The complete seven-declaration axiom audit
`ch5-original-recursive-realization-axioms01` passes in 40.648 seconds; every
declaration uses only `propext`, `Classical.choice` and `Quot.sound`.
Documentation links pass (963 files, 6892 local links), registration is
unique, and `git diff --check` passes. No new axioms, `sorry`, resource
increases or linter suppressions were added.
