# Explanation batch 72: Stage 4 DOWN on the actual fixed output

For a full atom subset with a unique incoming boundary bond, the source
molecule now directly produces a terminating counted DOWN run and complete
elementary tally on `generalCutOutputData data wf Aᶜ false`. The tally is
constructed from that same counted execution, retains its exact Four
counter, and has zero ThirtyThreeB and FortyFour counts.

The local no-bottom proof is reused from the original fixed-upper branch.
The corrected fixed-state port correspondence and literal owner/kind
decoders transfer its condition to the actual native fixed carrier. Native
regularity and the no-two-ov-segment property are derived from the actual
cut construction. No native initial-state or execution certificate is
assumed. The existing trace-to-run proof is made public without changing
its proof, and its previous SELECT consumer calls the shared declaration.

The other constructed output is `generalCutOutputData data wf Aᶜ true`,
the actual free complement. Its literal atom equivalence proves cardinality
`Aᶜ.card`, strictly smaller than the source since the boundary provides an
atom of `A`. This is not identified with the canonical `afterFreeCut A`
remainder, which would have the wrong boundary forms for a fixed cut.

Strict pinned Lean 4.32.1 compilation passed for the two changed modules
and the new actual-output module. The targeted trust-zero audit of the
four public declarations and the two previous consumers uses only
`propext`, `Classical.choice`, and `Quot.sound`. Default proof budgets,
linters and cached dependencies were retained.

This supplies the incoming branch on the genuinely changing carrier. A
global Four bound, good-UD preservation/loss and the repeated Stage 4
construction are still open, as are the remaining Chapters 12--13 chains.
