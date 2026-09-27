# Chapter 7: actual initial forest and combined matching budget

The [new real-scale consumer](../Boltzmann/Estimates/Proposition72RealScaleInitialAndMatching.lean)
reads the original initial set and its complete initial-link forest using
`equation571CanonicalInitialForest`, already proved and published. Lowest
layer one and bottom foresthood come from `RealScaleRegularFClauses`;
neither forest existence nor realization is a new premise. The chosen
forest realizes every original unordered initial-link label pair.

The counting carrier permits subsets of all original particle labels, a
larger finite ambient set than the first layer. This only enlarges the
upper bound; the actual reader retains exactly the original initial set.
The existing full-support forest count bounds all alternatives, including
empty support, by the original real-scale logarithmic power with exponent
`2 * sizeExponent * initialLinkParticleNumber`.

The complete initial-choice and interface-matching product is bounded by
`|log epsilon|^(2 * sizeExponent * definition71Rho)`. The proof adds the
actual initial support and selected crossing counts BEFORE charging the
sum to rho, so these factors share one budget. It does not multiply two
separately inflated rho bounds. Original graph encoding, root labelings,
all four source families and Proposition 7.5 remain outside this batch.

The module and all four public declarations passed strict trust-zero,
warnings-as-errors, no-autoImplicit checks at default resources. Public
axioms are restricted to Classical.choice, Quot.sound and propext. Exact
hashes, logs and scoped registration/documentation checks are frozen in
`tmp/CHAPTER7_INITIAL_MATCHING_BATCH/review_manifest.json`. Independent
review and integration are separate. The first matching batch is recorded
in [its progress note](CHAPTER7_ACTUAL_LAYER_MATCHING_PROGRESS.md).
