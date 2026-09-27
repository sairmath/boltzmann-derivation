# Chapter 7: actual layer forests and the complete extra-bond factor

Source: Proposition 7.2, proof part 2, printed page 63 of locked
arXiv:2408.07818v3. This batch constructs a literal forest/extra-edge split
and its quantitative extra-edge factor. It does not assume either as a
certificate supplied by a caller.

[FiniteMultigraphSpanningForest](../Boltzmann/Combinatorics/FiniteMultigraphSpanningForest.lean)
uses the existing distance-decreasing map to select original edge
identities. An actual ranked orientation proves these selected edges form
a forest on all original vertices. The selected edge count plus the
original component count equals the original vertex count. Consequently
the complementary edge count is exactly the original integral circuit
rank converted to a natural number. An equivalence enumerates every
complementary edge, retaining loops, parallel identities and isolated
vertices in the appropriate original carriers.

[Proposition72ActualLayerExtraBonds](../Boltzmann/HardSphere/Proposition72ActualLayerExtraBonds.lean)
applies this construction to the actual induced bond multigraph of each
layer. The complementary count is exactly the original layer recollision
number. Its word records both side ports of every remaining bond; decoding
either port recovers that same raw edge identity. The whole alternative
port-word carrier has cardinality `(4 * atomCount)^(2 * R)`. Thus the
two-endpoint exponent and all parallel bonds are retained. Global original
port names give an upper carrier, not a canonical graph code by themselves.

[Proposition72RealScaleExtraBonds](../Boltzmann/Estimates/Proposition72RealScaleExtraBonds.lean)
combines that exact count with the existing original-real-scale atom size
bound. The whole family of layer words costs at most
`|log epsilon|^(2 * (sizeExponent + 2) * definition71Rho)`. The sum of actual
layer recollision numbers is charged to the original rho; the constant four
is absorbed using the original smallness consequence `2 <= |log epsilon|`.

The missing graph step is still the exponential-size decorated forest
encoding with an actual molecule reconstruction modulo the original
isomorphism. These words alone do not determine the full molecule, and
their cardinality is not presented as a bound for the full root fiber.
Root labeling, final assembly for all four families and the physical
Proposition 7.5 equality remain separate. Existing plane-tree counts,
initial forests and layer matching results are reused, not replaced.

All three modules passed strict trust-zero compilation with warnings as
errors, no autoImplicit and default resources. Fourteen public declarations
passed the standard-three-axiom audit. The exact hashes, successful logs,
declaration list and scoped documentation/registration checks are recorded
in `tmp/CHAPTER7_SPANNING_EXTRA_BATCH/review_manifest.json`. Failed attempts
remain in the original local check logs and are not counted as passes.
