# Chapter 5: actual geometric operator product and complete raw fibers

The genuine geometric piece operators now have an exact finite-fiber
expansion in terms of their actual ordered prefix states. Their full
ambient-coordinate formula is read back to the EXISTING original
`geometricUnsignedOperator`, with the complementary output coordinates
fixed. Every raw preimage and every original geometric support indicator
is retained.

[Section5GeometricSourceNullImages](../Boltzmann/HardSphere/Section5GeometricSourceNullImages.lean)
proves outer-null image control for the actual `injectedFlow`, every
original-T1 prefix `stage`, and the candidate composition obtained by
adding original T2. Physical collision-word inverse volume laws control
each regular branch, with identity on the complementary coordinates.
The pointwise stationary exceptional fallback is included in the null
image proof. No global flow measurability assumption is supplied.
`composition` here denotes the actual T1 / geometric pieces / T2 map;
its identification with the whole selected geometric flow remains open.

[Section5GeometricPieceOperators](../Boltzmann/HardSphere/Section5GeometricPieceOperators.lean)
proves finiteness of every complete raw fiber of the actual injected
geometric update and of every original piece update. The physical BFK
backward decoder, split-coordinate chart and unchanged complement prove
this finiteness, including exceptional fallback inputs. `pieceSupport`
is exactly the preimage of the existing original geometric support under
the complete physical piece projection. `pieceUnsignedOperator` sums its
indicator and the full ambient density over every raw preimage.

[Section5GeometricOperatorReadback](../Boltzmann/HardSphere/Section5GeometricOperatorReadback.lean)
constructs the concrete coordinate insertion that replaces precisely the
piece's particles. The actual full raw fiber is equivalent to the actual
local geometric raw fiber, with the complement fixed at the output.
The inverse reconstructs every full input, including unsupported inputs.
`pieceUnsignedOperator_readback` therefore identifies the defined piece
operator with the EXISTING `geometricUnsignedOperator` on that original
piece and its inserted full density. The actual one-layer bounds give
the original horizon tau. This is a pointwise identity for every real
density and output, without integration or support injectivity premises.

[Section5GeometricOperatorProduct](../Boltzmann/HardSphere/Section5GeometricOperatorProduct.lean)
defines the actual ordered `operatorProduct` and proves
`operatorProduct_eq_rawFiber`. Finite fibers justify all sums and the
composition-fiber equivalence for arbitrary real densities. The result
uses precisely the original T1 prefix input of each piece and the
conjunction of all its original support indicators. Nothing is dropped
or identified within a raw fiber. `ae_operatorProduct_density_congr`
then uses the actual stage null-image theorem: almost every output
excludes all bad initial preimages at once, so AE equal input densities
have AE equal geometric operator products. The two densities are fixed
before this conull set.

The preceding
[actual geometric piece-support assembly](CHAPTER5_GEOMETRIC_SUPPORT_ASSEMBLY_PROGRESS.md)
is unchanged. This batch establishes actual piece-operator algebra,
not the comparison with the whole selected geometric operator in (5.92).
The reverse global geometric gate/support argument, (5.94), full nested
nonroot integral, complete original fiber evaluation, and unrestricted
original deletion-family existence remain separate obligations.
In particular, no Fubini theorem for arbitrary totalized real integrals,
unit fiber multiplicity, or equality with older causal replay is inferred.

All four modules use strict frontend checking with `--trust=0`,
`warningAsError=true`, `autoImplicit=false` and default resources.
All 13 explicit public declarations are registered centrally.
Frozen sources and receipts are in
`tmp/CHAPTER5_GEOMETRIC_OPERATOR_PRODUCT_BATCH`.
The integration reviewer owns full-project verification and publication.

| Module | Strict receipt | Seconds |
| --- | --- | ---: |
| Section5GeometricSourceNullImages | ch5-geometric-source-null-images01 | 43.176 |
| Section5GeometricPieceOperators | ch5-geometric-piece-operators02 | 18.518 |
| Section5GeometricOperatorReadback | ch5-geometric-operator-readback02 | 15.450 |
| Section5GeometricOperatorProduct | ch5-geometric-operator-product02 | 19.262 |

All 13 explicit public declarations pass the axiom audit in 29.659 seconds,
using only `propext`, `Classical.choice` and `Quot.sound`. Registrations
are unique; documentation links pass (973 files, 6939 local links), and
`git diff --check` passes. No new axioms, `sorry`, resource increase or
linter suppression was introduced. Source hashes and identical before/after
compile receipts are recorded in the manifest.
