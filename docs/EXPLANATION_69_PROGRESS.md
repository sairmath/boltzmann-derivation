# Explanation batch 69: original Run of the same actual tally

`p1218_selectPart_standalone_original_run` produces the actual standalone
counted execution and complete tally together with its original partial
Run. The original ordered step list is explicitly the map of that same
tally's ordered list: a native state `V` becomes
`U.state \ (A \ image decode V)`, and its piece becomes its literal decoded
image. Thus all original atoms outside the selected part are retained.

Decoder injectivity makes image commute with deletion. This proves both
the Run's consecutive-state chain and the complete fold of its remaining
state. The actual whole atom carrier decodes onto precisely `A`, so the
original Run starts at `U.state` and finishes at `U.state \ A`.

Batch 68 supplies the original elementary classification at every mapped
step. Its Four equivalence gives equality of list counts, hence the Run's
Four count equals the same native execution's `f`. The native unit bound
and positive-count/original-all-degree-four consequence are retained. The
native execution, tally and original Run are outputs of the source
producer; none is an input premise. No original run is reselected.

The new module passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. Its public declaration passed targeted trust-zero
axiom audit with only `propext`, `Classical.choice`, and `Quot.sound`.
Cached dependencies were reused.

This closes per-part original replay with an exact ordered-list identity.
The family replay must still retain these same actual part witnesses
through rebasing and concatenation, then connect to the original loss
consumers and Stage 4 iteration/error-top. No chapter closure is claimed.
