# Explanation batch 71: cleanup and loss for the same actual family replay

The actual standalone SELECT-family producer is now connected directly
to retaining upper cleanup and the original good-connection loss bound.
The once-produced original family replay `Q` is supplied to cleanup; the
resulting Run has exactly `Q.steps ++ K.steps`. Cleanup contributes zero
Fours, so the final Run retains the sum of the same actual native counters
and the `Y.card` bound.

The final original UD partition has proper lower layer, no degree-two
upper atom, and the full existing cleanup trace/remaining-state contract.
The immediate SELECT loss estimate applies to `Q`'s exact remainder.
Cleanup preserves its good connections, giving the final lower bound
`#good(U) - 10 * (ovComponentNumber(Z) + Y.card) ≤ #good(W)` on the
original edge carrier. All chosen actual native executions, tallies,
counter identities and per-part ordered original step maps remain in the
producer's conclusion. No actual execution or loss bound is assumed.

The previous cleanup proof after selection of a raw family Run was
extracted as `p1218_selectFamily_cleanup_from_run`. Its mathematical body
is reused; the old public source theorem keeps its statement and calls
this shared consumer. The new source producer passes the actual family's
chosen replay to it, so it does not reselect a raw family execution.

The changed cleanup module and new actual-family cleanup/loss module
passed strict pinned Lean 4.32.1 compilation. Targeted trust-zero axiom
audit covered both new declarations and the refactored old consumer;
all use only `propext`, `Classical.choice`, and `Quot.sound`. Cached
dependencies were reused, with default proof budgets and linters.

This closes the original-state cleanup/loss consumer of the same actual
SELECT executions. It does not yet reconstruct the entire subsequent
Stage 4 operation sequence on changing standalone molecule carriers or
close the Stage 4 iteration/error-top and remaining Chapters 12--13 chains.
