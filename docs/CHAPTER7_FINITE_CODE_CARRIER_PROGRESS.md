# Chapter 7: complete finite code carrier at the original numerical profile

Source: Proposition 7.2, proof parts 2--4, printed page 63, with the original
Definition 7.1 atom, recollision, crossing and initial-support numbers.

[Proposition72ActualCutNumericProfile](../Boltzmann/HardSphere/Proposition72ActualCutNumericProfile.lean)
proves that the actual singleton cut-code atom and extra-edge indices are
EXACTLY the original induced-layer atom and recollision counts. The atom
profile sums to the original total atom count. Canonical line coordinates
have the complete original occurring-line cardinality, including empty
lines. This reuses the existing original raw cut-rank transport; its missing
local compiled artifact was rebuilt without changing its source.

[Proposition72BoundedLayerCode](../Boltzmann/HardSphere/Proposition72BoundedLayerCode.lean)
constructs the finite layer carrier at fixed original m, R and s with a
uniform complete line bound P. The payload is the existing decorated
forest/extra-bond code and a bounded empty-edge count. Realizability and the
line bound are predicates, adding no witness count. Every candidate code's
canonical line carrier satisfies P. Actual original cuts are read into this
carrier using the proved exact original indices and complete empty bound.
The whole layer carrier has at most
`(3125 * 2^33)^m * (4m)^(2R) * (s+1)` choices.

[BoundedFinsetWords](../Boltzmann/Combinatorics/BoundedFinsetWords.lean)
proves the full bounded-subset estimate `(card alphabet + 1)^K` by an
injective padded word with exact membership recovery, including zero cases.
[Proposition72CanonicalInitialLinkCount](../Boltzmann/HardSphere/Proposition72CanonicalInitialLinkCount.lean)
uses the EXISTING complete original canonical forest and raw-link/pair
equivalence to prove original linkCount <= s0. All initial pairs fit the
same canonical line carrier's bounded-subset choices, with at most
`(P^2+1)^s0` alternatives. The actual bottom reader preserves every pair;
every noninitial layer has exactly the empty link code. This factor occurs
once, not at every layer. Diagonals remain allowed in the enlarged carrier.

[Proposition72FiniteCodeCarrier](../Boltzmann/HardSphere/Proposition72FiniteCodeCarrier.lean)
assembles the complete FINITE DEPENDENT carrier: all bounded layer codes,
all root subsets, every full adjacent matching graph, all initial-link pairs
at the first layer, and only the terminal root-label graph. Its bound counts
the whole dependent sum and all decoration fibers, uniformly over all layer
code alternatives. It includes the original exponential atom factor and
the full two-endpoint recollision, root, matching, initial-link and terminal
label factors exactly once. Empty interfaces, empty alphabets and zero
cardinalities are included without positivity assumptions.

The earlier actual decoder already constructs the original labeled
isomorphism from equal actual coordinates. The remaining work is the full
actual reader into this fixed-profile carrier, the numerical-profile union,
and the final original REAL-scale bound on that full carrier and original
real-family quotient. The auxiliary exact-F quotient is not substituted for
the original real family. The other three Proposition 7.2 families and
Proposition 7.5 remain unfinished.

All five modules passed strict trust-zero, warnings-as-errors and
no-autoImplicit checks at default resources. Public declarations, including
the named finite-carrier instance, are audited. Successful receipts and
source hashes with scoped documentation/registration checks are frozen in
`tmp/CHAPTER7_FINITE_CODE_CARRIER_BATCH/review_manifest.json`.
Independent integration review remains separate from author checks.
