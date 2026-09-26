# Explanation batch 63: actual NoTwo and standalone SELECT/DOWN tally

## Constructed native execution and output

`p1218_selectPart_standalone_countedRun` takes the original well-formed,
regular, NoTwo molecule, canonical UD data, and a part of the already
produced SELECT family. It constructs the first standalone fixed output
and cuts that part as free inside this output. On the resulting actual
standalone molecule, its initial remaining set is `univ`.

The initial no-C-bottom-fixed-end property is derived from the proved
owned-port correspondence, literal owner decoding and the original
canonical lower property. Exact native degrees follow from batch 62 and
are three or four. Existing standalone regularity is reused. No native
initial-state, regularity, NoTwo, shape, or execution certificate is an
input. Native DOWN produces a counted execution with empty final remainder;
all reachable states retain invariant/MONO and every nonempty step is
elementary, with neither FortyFour nor ThirtyThreeB shape. The returned
DownTrace has exactly the counted execution's Four counter.

`p1218_selectPart_standalone_tally` serializes that same native trace into
the existing `proposition1217Tally`. Only empty bookkeeping steps are
omitted. Each nonempty piece is prepended at its exact current native state;
head, chain and state-subset conditions are proved. Its start is the whole
actual atom carrier, its remainder is empty, its Four count equals the
same native execution's counter, and its ThirtyThreeB/FortyFour counts are
zero. The tally is a proved output of the original producer, not an input
record asserting the desired conclusion.

## Actual NoTwo preservation

`p1218_generalCut_noTwoOvSegments` proves NoTwo for the entire actual
relined general cut. Selected ports use the proved lift of original
maximal-segment connectivity. For a nonselected port on a segment with a
second distinct atom, direction totality supplies a live port of that same
owner. Its actual bond form excludes an inherited original end. If its
original class were affected, the affected-bond theorem would force that
owner to be selected. Thus the class is untouched and the exact untouched
class equivalence applies. No C-only hypothesis is introduced.

`p1218_actual_output_noTwoOvSegments` then restricts this result to either
actual standalone output. It reuses the existing complete-component
realization's segment maps and reflects membership using the literal atom,
port and edge inverses. Both applications needed for the native SELECT
output are constructed inside the execution theorem.

## Verification and remaining obligations

All three new modules passed pinned Lean 4.32.1 with trust zero, warnings
as errors, auto-implicit variables disabled, and default proof budgets.
The existing standalone regularity module was compiled once because its
local object file was absent; its source and the already delivered modules
were unchanged. No frozen package rebuild or whole-project audit was run.
The targeted audit checks all four new public declarations; each uses only
`propext`, `Classical.choice`, and `Quot.sound`.

This batch closes actual standalone NoTwo and the per-SELECT-part native
counted elementary tally. It does not yet transport every later native
state and output back to the original retained component, prove family
count aggregation or Stage 4 iteration/error-top, or close Chapters 12--13.
The original Four/loss bounds still need to be attached to the same native
executions through the remaining transport and charging chain.
