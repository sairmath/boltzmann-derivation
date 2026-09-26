# Explanation batch 74: original full-component budgets for actual fixed outputs

Both actual Stage 4 boundary-direction producers now construct their same
native execution and tally with the Four bound given by original full bond
components wholly contained in `A`. The older producer interfaces remain
unchanged and forget only this stronger conclusion.

The central result applies to every full component of the constructed
fixed output, without assuming that output is connected. First, native
degrees in any remaining atom subset equal original degrees in its literal
decoded image. Retaining a whole native component retains its native
degrees, so the image of a full native component has all original degrees
four. The existing all-degree-four closure lemma supplies a whole original
full component inside that image. Actual output parent bonds decode to
original nonempty parent paths, giving the reverse containment. Thus the
image is exactly one whole original full component, contained in `A`.
Injectivity of the literal atom decoder separates distinct full components.

For native DOWN on a disconnected input, a decreasing finite budget of
untouched original full-component identities bounds the Four count along
the same trace. Its local all-degree-four fact is extracted verbatim from
the existing `downIsFull_of_pieceIsFour` proof, which now calls that shared
fact; the older theorem's signature is unchanged. The orientation-neutral
component closure proof is reused from the existing UP budget. The actual
UP branch uses the existing general UP trace budget directly.

The source producers derive their own native initial conditions, runs and
tallies. They add no execution, connectedness or numerical assumptions,
and do not choose a replacement execution for the count. Atom-free edges
are not confused with full atom components.

All five changed/new Lean targets passed strict pinned Lean 4.32.1
compilation with default budgets and linters. The targeted trust-zero audit
covers eight new public declarations and the three modified old consumers;
all use only `propext`, `Classical.choice`, and `Quot.sound`.

This proves the original-component Four charge for one actual fixed cut
and its UP/DOWN tally. Preservation of the free complement's UD structure,
good-connection loss and the repeated changing-carrier Stage 4 construction
remain open. No whole-Chapter completion is claimed.
