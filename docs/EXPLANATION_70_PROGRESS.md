# Explanation batch 70: family replay retaining actual executions

`p1218_selectFamily_standalone_original_run` chooses each actual standalone
counted execution, complete tally and exact original replay together. The
existing SELECT terminal-separation proof rebases those same original
part runs after earlier parts. The existing chronological assembler then
concatenates them, yielding an original Run from `U.state` to
`U.state \ family.biUnion id`.

The combined Run's Four count is exactly the sum of the chosen actual
native counters and is at most `Y.card`. Every original piece remains
Two, Three, Four or ThirtyThreeA. Each chosen part Run remains available,
together with its native counted execution, complete tally, exact Four
counter, zero ThirtyThreeB/FortyFour counts, and explicit ordered-step map
from that same tally. No actual execution or original Run is an input or
is replaced during assembly.

The existing private assembler is now public as
`p1218_selectFamily_assemble_original_runs`, with its proof unchanged.
The previous raw-incidence family consumer retains its statement and
calls the renamed shared assembler. The original rebasing and charge
proofs are reused without duplication.

The changed assembler module and new actual-family module passed strict
pinned Lean 4.32.1 compilation. Targeted trust-zero axiom audit covers
the two new public declarations and the changed original family consumer;
all use only `propext`, `Classical.choice`, and `Quot.sound`. Default
budgets and linters remain enabled, with cached dependencies reused.

This closes original family replay and its actual native Four budget.
The same Run must still be passed to upper cleanup and loss consumers;
it is not yet a single combined reconstructed standalone operation branch
or the completed Stage 4/error-top producer. Chapters 12--13 remain open.
