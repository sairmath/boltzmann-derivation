# Chapter 7: actual adjacent-layer matching count

This batch proves the adjacent-layer identification factor in part 3 of the
proof of Proposition 7.2, printed page 63 of locked arXiv:2408.07818v3.
It preserves the original real scales, original crossing lines and
Definition-7.1 complexity. It does not assert the complete proposition.

## Exact count and actual reader

[Proposition72AdjacentLayerMatchingCount](../Boltzmann/HardSphere/Proposition72AdjacentLayerMatchingCount.lean)
counts two selected subsets of size `s` and every bijection between them.
For finite carriers `P` and `Q`, the count is exactly
`choose(|P|,s) * choose(|Q|,s) * s!`, and is at most `(|P|*|Q|)^s`.
Both statements include the empty case and the complete factorial factor.

[Proposition72ActualAdjacentLayerMatching](../Boltzmann/HardSphere/Proposition72ActualAdjacentLayerMatching.lean)
reads such a choice from the two actual consecutive layer cuts. It reuses
the existing crossing-line/adjacent-pair equivalence and literal cut naming
maps. Its decoding theorem proves that matched names denote the same
original particle line, including atom-free lines. The count applies to
all alternative subset/bijection choices, not just this selected reader.

[Proposition72RealScaleLayerMatchings](../Boltzmann/Estimates/Proposition72RealScaleLayerMatchings.lean)
uses the existing size estimate for `RealScaleRegularFClauses`. For any
finite set of layer interfaces, the cardinality of the full product of
matching choices is at most
`|log epsilon|^(2 * scales.sizeExponent * M.definition71Rho)`.
Here `sizeExponent` depends only on dimension and layer count. The source
assumes `1 <= dimension` and `Gamma + 2 <= |log epsilon|`; it does not
replace the real recurrence by floor-before-power natural caps or assume
the desired counting bound. The original total crossing count is bounded
by the original rho. A separate reader constructs the actual family for
consecutive interfaces.

## Reuse and remaining work

The exact root-fiber finiteness, plane-tree counts, initial-set/forest
choice counts and real-scale size bounds already exist and are reused.
This batch supplies ten public declarations in three modules. The complete
decorated graph/forest encoding and reconstruction, initial-forest reader,
root-label bookkeeping and final quantitative assembly for all four paper
families remain separate obligations. Proposition 7.5's physical
prescribed-event identification also remains open. No chapter closure is
claimed from this factor alone.

The three modules passed strict compilation with `--trust=0`, warnings as
errors and `autoImplicit=false`, at default resources. Successful source
hashes and the ten-declaration public axiom audit are frozen in the local
`tmp/CHAPTER7_LAYER_MATCHING_BATCH` review receipt. The earlier Chapters 1--7
preservation checkpoint is retained unchanged. Independent integration
review is separate from these author checks.
