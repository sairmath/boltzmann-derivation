# Chapter 5: original geometric source weights and cut recovery

This batch connects the actual C-molecule source terms in (5.86)--(5.87)
to end-decoration invariance and to ordinary cuts of the actual glued
candidate. The original regular representative sequence, its previous and
current root sets, and the original literal initial forest remain fixed.
No condition removes consumed fixed ends from the source index.

[Section5GeometricCSourceWeight](../Boltzmann/HardSphere/Section5GeometricCSourceWeight.lean)
uses the literal marked input: the complementary product of the original
one-particle factors and the entire previous-H function, evaluated at its
actual physical labels. This input is definitionally the existing marked
(5.42)/(5.86) input. The source step uses the genuine geometric unsigned
operator, the original root chart, nonroot Lebesgue volume and epsilon
factor. Free end retagging preserves the entire step pointwise. The same
literal forest realizes the initial links before and after retagging.
Starting from that forest's original H0 tensor and pair-distance factors,
the complete nested source evaluation is unchanged at every prefix when
all C pieces are freely retagged.

[Equation588GeometricCutRecovery](../Boltzmann/HardSphere/Equation588GeometricCutRecovery.lean)
recovers an actual data isomorphism between the free retags of the ordinary
cut and original source piece. Its atom, edge, port, line and link maps
are the previously constructed cut/source maps. It also preserves stored
bounds, atom layers, line lifespans and actual unordered link endpoints.
There is no consumed-free premise. Retag invariance gives the original
cut/source geometric governing equality for every history and pair, and
the original C operators agree on one output conull set before all inputs.
This does not assert that the original cut and source are isomorphic.

[Section5GeometricCSourceNaturality](../Boltzmann/HardSphere/Section5GeometricCSourceNaturality.lean)
then identifies the actual marked inputs, not independently supplied
densities. A physical-label-preserving isomorphism transports each previous-H
coordinate and reindexes the complementary tensor. The actual root/nonroot
product chart and volume-preserving nonroot map give equality of source
steps on the same literal current-H root configuration. One root conull
set works before all one-particle and previous-H functions. For the actual
cut/source map, every physical label is preserved using the original
inherited-label kernel; cut marking inclusion and root equality are derived.
Combining this with retag invariance proves equality of the ORIGINAL cut
and ORIGINAL C-source step, including their own input, nonroot integral
and epsilon factor.

Scope is precise: the operator and source-step results require C-molecules
and use their actual self O-deletions. The governing-Boolean comparison and
retagged data recovery have no C restriction. Real integrals keep their
usual Bochner totalization; these theorems do not assert integrability at
every root or nonzero weight. The nested retag identity compares two
evaluations of the same given source sequence; it does not assert that the
retagged sequence belongs to the same exact-F class. The cut/source step
identity uses the same prior function on both sides, and is not yet an
identity between the complete independently indexed canonical-cut and
source nested evaluations.

The remaining (5.87)--(5.88) problem is the actual original source-class
fiber and its weighted multiplicity. The paper keeps Definition-3.3
classes, while merging adjacent ends erases consumed endpoint decorations.
The existing literal-source noninjectivity theorem concerns that original
domain, but does not establish a nonzero physical example. Equal C-source
steps do not justify dropping distinct source classes or prove that their
extra contributions vanish. This batch introduces no new quotient,
coefficient or source restriction. The mixed C/O extension and the actual
weighted source-fiber sum are still required before claiming the original
reindexing or Proposition 3.25. Existing (5.89)--(5.91) forest, birth-factor
and volume identifications are not replaced or reproved here.

All three modules pass the strict frontend with `--trust=0`,
`warningAsError=true`, `autoImplicit=false`, and default resources:

| Module | Evidence | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| Section5GeometricCSourceWeight | ch5-c-source-weight03 | 30.783 | 21ec4b1d536a6686e25e2df59dff656aa42eeeeeac8421ededdadfce9260662b |
| Equation588GeometricCutRecovery | ch5-geometric-cut04 | 20.054 | cf98e37f090a7f03b632a4194a3d7857e9ffc63bb4b42479a229e39f4fd083f4 |
| Section5GeometricCSourceNaturality | ch5-source-naturality02 | 40.574 | d9bab0bc7a9a8882d397c4bd086b3f2d4fba12a55802a4a61cc9f779c7370b0f |

All 19 public declarations are registered exactly once. The combined
`ch5-geometric-source-cut-axioms02` audit passes in 23.970 seconds; every
public declaration uses only `propext`, `Classical.choice` and `Quot.sound`.
Documentation links pass (943 files, 6859 local links), as does
`git diff --check`. No new axioms, `sorry`, linter suppressions or resource
increases were introduced. Receipts and frozen sources are in
`tmp/CHAPTER5_GEOMETRIC_SOURCE_CUT_BATCH`.
The author ran targeted strict verification; the integration reviewer owns
the full-project checks and publication.
