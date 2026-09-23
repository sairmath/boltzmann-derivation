# Original (5.87) index versus native consumed-free source classes

Locked source: arXiv:2408.07818v3, full printed pages 25--28, 30--32,
41, and 56--59, read directly from the local PDF on 2026-09-20.

## What the source actually states

* Definition 3.1(1b), page 25, permits fixed as well as free nonempty
  ends; empty ends are always free.
* Definition 3.2, page 26, defines fullness as absence of fixed ends.
  It does not impose fullness on every subsequent molecule.
* Definition 3.3 preserves molecule structure, including the endpoint
  status supplied by Definition 3.1, while forgetting non-root labels.
* Definition 3.8, page 28, relates ov-segments to maximal trajectory
  pieces, events, line owners and layer windows. It contains no clause
  rejecting fixed ends.
* Definition 3.20(1), pages 31--32, and Definition 5.7(3), page 41,
  list the actual regular-family conditions without an explicit Full
  clause. A Full restriction is therefore an additional source
  interpretation, not a theorem obtained by reading Definition 3.2.
* Equation (5.87), page 57, chooses the independent regular piece
  classes, previous-root subsets and literal initial forest. The text
  then invokes class-invariance to work with unlabeled pieces.
* The construction before (5.88) merges adjacent matching top/bottom
  ends into bonds. Such merging forgets the free/fixed distinction of
  each consumed nonempty end. The original (5.88) displays no factor
  compensating for that multiplicity.

## What is already proved without an extra source assumption

`Section5Equation588StructuralClassEquiv.lean` gives a real bijection
between the independently specified coherent consumed-free classes and
the **original**, unrestricted exact-F terminal-root fiber. The source
relation uses actual piece data isomorphisms, interface squares and exact
terminal root labels, not equality of candidate images.

The condition is local: only actually consumed nonempty ends must be
free. Fullness of the entire pieces is not required. The ordinary cuts
of every original exact-F molecule automatically satisfy that condition,
as proved in `LayerCutConsumedEndsFree.lean`. The complete raw-iso
criterion in `Equation588CandidateLayerCutIsoCriterion.lean` proves that
the condition is necessary as well as sufficient for ordinary-cut
recovery, even if arbitrary raw carrier maps are permitted.

`Section5Equation588LiteralInitialForestIndex.lean` additionally chooses
the literal forest before candidate construction and proves its
realization fiber is `Unique`. It establishes no unexplained forest
factorial or extra multiplicity. It retains the consumed-free condition
explicitly and is not asserted to be the full printed independent index.

## Why silently discarding other independent pieces is not justified

`SingleCollisionFixedEnd.lean` constructs a genuine well-formed
one-C-atom molecule with one fixed bottom end and proves its exact
Definition-5.7 regular membership and non-fullness.

`Equation588FixedEndQualifiedCounterexample.lean` supplies an actual
qualifying regular sequence, source-derived label kernel, literal empty
forest and genuine original exact-F candidate. A consumed fixed endpoint
at every non-first layer prevents **any** raw-isomorphic ordinary-cut
recovery. The numerical caps are instantiated separately in
`Equation588FixedEndConcreteParameters.lean` and
`Equation588FixedEndConcreteObstruction.lean`.

In the current formalization one cannot assert that every fixed-ended
piece has empty reduction support. `OneCollisionReductionFixedBottom.lean` constructs
`definition73OneCollisionFixedBottomReduction`, an actual associated
topological reduction of the strict two-particle one-collision trajectory
to this fixed-bottom molecule. This witness is not by itself a selected
prescribed-flow/positive-weight theorem, nor does kernel acceptance alone
establish that the source interpretation of this certificate is complete.
It rules out a blanket reduction-level fixed-end exclusion for the
CURRENT certificate. A physical support-vanishing claim would need a
new, genuinely stronger dynamics or source-faithfulness argument.

## Endpoint semantics cross-check

The full text and rendered Figure 5 on printed page 28 were inspected,
alongside Definition 3.1(1b), Definition 3.1(2), and the complete physical
dictionary Table 3 on page 189. Table 3 identifies ends with first/last
linear pieces but provides no separate entry for free versus fixed status.
Definition 3.8's four explicit clauses correspond to the current
certificate fields: oriented event incidence, collision bijection and
overlap injection, strict parent chronology, same-line particle identity,
and actual layer windows. None of the four textual clauses says that a
piece reaching time zero or the final boundary forces a free endpoint.
The fixed-bottom one-collision witness preserves the proper incoming
germ and genuine first linear piece, rather than mapping that end to an
interior piece or deleting the initial boundary.

Nevertheless Remark 3.9's uniqueness claim for C-molecule reductions
strongly indicates a canonical endpoint convention: arbitrary independent
free/fixed decorations would defeat that uniqueness. Figure 5 depicts
free-ended output but is an example, not an explicit universal axiom.
The Section-7 edge-integral semantics also distinguishes free variables
from fixed parameters, while the earlier Definition-3.22 flow/input
objects do not parameterize fixed-end values. Thus it is plausible that
fullness/canonical free endpoints are an intended implicit convention of
the cumulant expansion, or that a missing source-faithfulness restriction
belongs in its reduction/regular-family interface. This audit does not
claim to refute the paper. It isolates the exact convention that must be
made explicit and justified before changing shared carriers or declaring
the original weighted identity closed.

## Exact remaining obligation

To turn the proved native class bijection into the printed weighted
(5.88), one must justify which independent (5.87) pieces are counted and
with what weights. Legitimate routes include an explicit source-supported
restriction of the original family, or a proved original-operator support
and multiplicity theorem on the larger independent domain. One cannot
replace that obligation by an image subtype, a label-kernel hypothesis,
an arbitrary class-invariant weight, or an assumed (5.88) equality.

The actual (5.90) epsilon/volume and (5.91) density identities, the
same-boundary initial-link factor transport, and the initial T1 shear
remain valid on their stated domains and do not discharge this index
obligation. The supported prescribed-flow composition (5.92)/(5.94)
is another separate remaining obligation.

