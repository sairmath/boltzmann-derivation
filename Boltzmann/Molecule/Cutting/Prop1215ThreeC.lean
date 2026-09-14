import Boltzmann.Molecule.Cutting.EntryExit
import Boltzmann.Molecule.Cutting.Option1Run
import Boltzmann.Molecule.Cutting.Prop1215Counting
import Boltzmann.Molecule.Cutting.Remark106

/-!
# Proposition 12.15(3c): the two UD connections and the quarter density

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 147-149.

## The statement, printed page 147, verbatim

> "(3) If `zD` exists, then after Option 1, the molecule `M_UD` consists of
>      parts of `M~_zU`, parts of `M~_zD`, and `Y`. ...
>       (c) Define the set of UD connections to be the set of bonds
>           connecting an atom in `M_U` and an atom in `M_D`.  We say two UD
>           connections are connected via `M_D`, if the `M_D` endpoints of
>           them belong to the same connected component of `M_D`.  Then,
>           there exist at least `(rho'''/4)` many UD connections, such that
>           each UD connection is either connected to another UD connection
>           via `M_D`, or has its `M_D` endpoint belonging to component of
>           `M_D` that contains a deg 3 atom."

## The claim and its use, printed page 148, verbatim

> "Now we claim that after Option 1, for each `p` in `S3`, there exists a UD
> connection `e` in `M_UD` such that (i) it is either connected to some other
> UD connection `e'` via `M_D`, or has its `M_D` endpoint in a component of
> `M_D` that contains at least one deg 3 atom, and (ii) it either belongs to
> `p`, or its `M_U` endpoint belongs to a connected component of `Y`
> intersecting `p`.  Once this is proved, is follows from (ii) that the UD
> connection obtained for different `p` must be different (because each `Y`
> intersects a unique `p`), so the desired result (3c) follows from (i)."

## The construction, printed page 149, verbatim

> "To prove the above claim, first assume there exists `p' /= p` and
> `p' not in S1` such that `p ~_zD p'`.  Since `p in S3 subset S2 subset S`
> and `p' not in S1`, we know that `p` intersects `M~_zU`, and either does
> not intersect `M~_(zD:zU)`, or intersects a unique component `Z` of
> `M~_(zD:zU)` contained in `Y`; moreover `p' not in S1` must either
> intersect `M~_zU`, or intersect a unique component `W /= Z` of
> `M~_(zD:zU)`.  Since `p ~_zD p'`, we consider a path going from an atom on
> `p` to an atom on `p'` within `M~_[zD:z0]`.  This path must enter `zD`
> because `p /~_z p'` for the layer `z > zD`; moreover, it must then exit
> `zD` because in the end it reaches `p'` which contains an atom in either
> `M~_(zD:zU)` or `M~_zU`.
>    Consider the first entry and first exit to `M~_zD`, then we can find two
> bonds `e` and `e'` such that (i) each has only one endpoint in `M~_zD` and
> these two endpoints (say `n` and `n'`) belong to the same component `X` of
> `M~_zD` before Option 1, (ii) either `e` belongs to `p` or the other
> endpoint of `e` belongs to `Z`, and (iii) either `e'` belongs to `p'` or
> the other endpoint of `e'` belongs to a component `Z1` of `M~_(zD:zU)`
> other than `Z` (which may or may not be `W`).  See Figure 55.
>    Now we consider the behavior of `(e, e')` under the cutting operations
> in Option 1.  Clearly each cutting in Option 1 (ii) cannot break the
> maximal ov-segment containing `e` (i.e. cannot cut any atom in this
> ov-segment as in Definition 8.3), because we only cut components not
> contained in `Y`, and any deg 2 atoms that are subsequently cut in Option 1
> (ii) must belong to `M~_zD` (resp. `M~_zU`) and must be O-atom or have two
> top (resp. bottom) fixed ends.  Since the component `X` has at least one
> bond connecting to `M~_zU u Y` and is thus not cut as free in Option 1
> (iii), we know that `e` remains a UD connection after Option 1.  Moreover,
> if the component `X` is not affected by the cuttings in Option 1 (i.e. no
> atom in `X` is cut, and no fixed end is created at atoms in `X`), then we
> must have `Z1 subset Y` so `e'` is also a UD connection that is still
> connected to `e` via `M_D` even after Option 1; if `X` is affected, then
> the (possibly new) component of `X` containing `n` will contain at least
> one deg 3 atom after Option 1 (cf. Remark 10.6).  In either case the
> desired property for `e` follows.
>    Finally, if the above `p'` does not exist, then `p` must form a cycle.
> In this case, using this cycle within `M~_[zD:z0]` and note that `M~_zD`
> itself is a forest, we can still find the `e` and `e'` satisfying (a)-(c)
> above with `e /= e'`, except that it is now possible to have `Z1 = Z`; but
> this does not affect the proof, and the same arguments as above then proves
> (3c)."

## Page 148, inside the proof of (3b), verbatim

> "This claim then implies that this component within `W` must stay in `M_D`
> instead of being included in `M_U` (see Figure 53)."

This sentence occurs exactly ONCE in the source, here, on printed page 148,
inside the proof of (3b) ("the number of components of `M_D` is at least
`G`"), and it is a CONSEQUENCE of that proof's claim - "it must still contain
a component that has at least one UD connection and either another UD
connection or a deg 3 atom" - not a step of (3c).  IT IS NOT ON PRINTED PAGE
149, and page 149 justifies the survival of `e` by a different sentence:
"Since the component `X` has at least one bond connecting to `M~_zU u Y` and
is thus not cut as free in Option 1 (iii), we know that `e` remains a UD
connection after Option 1."

This file uses the page 148 wording as the name of its second survival step,
and the DIRECTION OF IMPLICATION IS INVERTED when it does: page 148 derives
"stays in `M_D`" from goodness, while this file assumes "stays in `M_D`" (as
the printed case split of page 149) and derives `IsConnection`, taking
goodness separately from `halt`.

## What this file proves

Everything is read off the pieces already in the repository: `EntryExit` for
the first entry and the first exit, `Prop1215Counting` for `|S3| >= 0.8
rho'''`, `UDMolecule` for `M_U`, `M_D`, UD connections and goodness, and
`Option1Run` for the molecule that an execution of Option 1 leaves.  Nothing
in this file asks for a TERMINATING execution except
`vac_udConnectionBound_of_opt1Run`: `M.Opt1Reaches` is
`Relation.ReflTransGen`, so everywhere else the zero-step run, in which
nothing has been cut at all, satisfies the execution hypothesis.

* `tc15_sameComponent_of_avoids` and `tc15_meets_of_not_sameComponent` are
  the printed "This path must enter `zD` because `p /~_z p'` for the layer
  `z > zD`": a walk inside `M~_[zD:z0]` that never meets `M~_zD` keeps its
  two endpoints in one component of `M~_(zD:z0]`.
* `tc15_exists_crossing_of_walk` is the printed "Consider the first entry
  and first exit to `M~_zD`, then we can find two bonds `e` and `e'` such
  that (i) each has only one endpoint in `M~_zD` and these two endpoints
  (say `n` and `n'`) belong to the same component `X` of `M~_zD`", with the
  first entry bond's outer endpoint joined to the first atom of the walk
  inside `M~_(zD:z0]`, which is the printed clause (ii).
  `tc15_exists_distinct_crossing_of_walk` adds the printed `e /= e'` of the
  cycle case, with the printed reason: `M~_zD` itself is a forest, but
  without the printed clause (ii), which the forest variant of `EntryExit`
  does not expose.
* `tc15_exists_partner_of_mem_S3` is the printed "first assume there exists
  `p' /= p` and `p' not in S1` such that `p ~_zD p'`", and
  `tc15_entryExitPath_of_linesConnectedVia` turns that relation into the
  printed path, modulo the side conditions of gap 1 below.
* `tc15AttachedTo` is the printed clause (ii).  Its second alternative is
  produced by `tc15_exists_attached_crossing`, which puts the entry bond's
  `M_U` endpoint in `Y` inside a component of `Y` meeting `p`; its first
  alternative, "`e` belongs to `p`", is produced by
  `vac_exists_connection_of_lineCrossing` and by
  `usv_exists_connection_of_lineCrossing` out of the printed first case of
  page 149, in which `p` does not intersect `M~_(zD:zU)` at all; the two
  differ only in how much survival they ask for, see gap 2 below.
* `vacEntryPathOrLineCrossing` is the printed case split of page 149
  itself: `p` "either does not intersect `M~_(zD:zU)`, or intersects a
  unique component `Z` of `M~_(zD:zU)` contained in `Y`".  In the second
  case the printed path leaves `p` at an atom outside `M~_zD`, which is
  `tc15EntryExitPath`; in the first case every atom of `p` inside
  `M~_[zD:z0]` lies in `M~_zD`, and the bond clause (ii) names is the bond
  of `p` itself running from `M~_zD` to `M~_zU`, which is
  `vacLineCrossesToUp`.
* `vac_isConnection_of_upEnd` turns the printed survival sentences into
  `UDMolecule.IsConnection` for a bond whose `M_U` endpoint lies anywhere in
  `M~_zU u Y`, the set of the printed "the component `X` has at least one
  bond connecting to `M~_zU u Y`"; `tc15_isConnection_of_crossesAt` is its
  case `Y`.  The cut state is a free variable in both: nothing in either
  statement ties it to a run of Option 1.
* `tc15_line_eq_of_attachedTo` is the printed "the UD connection obtained
  for different `p` must be different (because each `Y` intersects a unique
  `p`)", and `tc15_card_le_card_udConnections` is the resulting injection
  of `S3` into the set of UD connections.
* `tc15_udConnectionBound_of_entryExitPath` is Proposition 12.15(3c) under
  the hypotheses that the gap list below enumerates: a quarter of `rho'''`
  bounds the number of UD connections, because eight tenths of it bounds the
  size of `S3`, and every UD connection is good by Proposition 12.15(3b).
  `vac_udConnectionBound_of_lineCrossing` is the same conclusion with the
  printed path alternative dropped, which is all that is left of the printed
  case split when `zD` is the highest thin layer below `zU`.  It asks the two
  printed survival sentences only of the ONE bond that this alternative
  produces for the line in hand, which is `usvLineCrossesToUpStays`, and not
  of every bond attached to that line; see gap 2 below.
* `tc15_opt1UDMolecule_up` and `tc15_opt1UDMolecule_down` identify `M_U` and
  `M_D` of the UD molecule that the execution of Option 1 in `Option1Run`
  builds with the sets that Proposition 12.15(3) defines.  They discharge
  the hypotheses `hup` and `hdown` of that theorem and nothing else: an
  `Opt1Setup` carries `zD`, `zU` and `Y` as free fields, so identifying them
  with the layers of Definition 12.12 and the set of Proposition 12.13 is
  not done here, and neither is any other hypothesis of the theorem.
* `tc15_udConnectionBound_of_opt1Reaches` and
  `vac_udConnectionBound_of_opt1Reaches` are those two theorems instantiated
  at a state that an execution of Option 1 reaches: `state` is
  `fin.remaining` for `M.Opt1Reaches C (opt1Start C) fin`, which neither of
  them constrains to be terminating.  Their survival input is
  `vac_attachedSurvives_of_reaches` and `usv_lineCrossesToUpStays_of_reaches`
  respectively, and OF THE TWO PRINTED SURVIVAL SENTENCES OF PAGE 149 ONLY
  THE FIRST IS DISCHARGED THERE.  The second still comes from a hypothesis,
  the printed case split in its affected form; gap 2(d) below states what
  that hypothesis is worth, and why the two dichotomy forms are not the ones
  carried.  The line-up with
  `C : M.Opt1Setup` needs no equation at all: `hbond`, `Rf`, `zD`, `zU` and
  `Y` are the fields `C.hbond`, `C.refinement`, `C.zetaD`, `C.zetaU` and
  `C.Ycomp`, and the hypotheses `hYsub` and `hparent` are the `Opt1Geometry`
  fields `ycomp_subset` and `parentThin`.
  `vac_udConnectionBound_of_opt1Run` goes one step further and instantiates
  `U` itself at the `M_UD` that `Option1Run` builds, discharging `hup` and
  `hdown` by the two `rfl` lemmas above.  What none of the three lines up is
  `zU`, and `zD` only through an identification hypothesis: see gaps 10 and
  8.

## The survival sentences against the execution of Option 1

The section of this file whose declarations carry the prefix `srv` reads the
FIRST of the two printed survival sentences of page 149 off an execution of
Definition 12.14, Option 1, as `Option1Run` models it, for the bonds running
from `Y` down into `M~_zD`.  The second sentence is not read off the
execution anywhere in this file: it comes from the printed case split, and
gap 2(d) below says what form that is carried in and why.

* `srv_remaining_eq_sdiff` and `srv_cut_mem` say what a legal step of Option
  1 does: it removes exactly the atoms it records, and every recorded atom
  lies in one of the four named sets of the printed steps (i), (ii) and (iii)
  or is a deg 2 atom of one of the two printed loops.
* `srv_segmentAtoms_subset_downZone` is the printed "because we only cut
  components not contained in `Y`": the maximal ov-segment of a bond whose
  parent endpoint lies in `Y` hangs from a BOTTOM port of an atom of `Y`, so
  the ov-segment clause of `Opt1Geometry` keeps all of it inside `Y u V`,
  which `opt1_downZone_not_mem_cuts` shows none of the four named sets meets.
* `srv_childAtom_mem_bandV` is the printed "the component `X` has at least
  one bond connecting to `M~_zU u Y` and is thus not cut as free in Option 1
  (iii)": the bond itself puts its `M~_zD` endpoint into the set `V` of
  Definition 12.14.
* `srv_segmentIntact_step` and `srv_segmentIntact_of_reaches` run that along
  a whole execution, and `srv_segmentSurvives_of_reaches` is
  `tc15SegmentSurvives` for any state Option 1 reaches from `opt1Start`,
  modulo the deg-2 remainder `srvSegmentNoDegTwo`.
  `srv_segmentNoDegTwo_of_residual` discharges that remainder everywhere the
  execution can: `srv_degreeIn_eq_four_of_cAtom_Ycomp` at the C-atoms of `Y`,
  which carry no fixed end at all and hence have degree four, and
  `srv_three_le_degreeIn_childAtom` at the `M~_zD` endpoint of the bond,
  which carries the bond on a top port and no fixed end on either bottom
  port.  What was left of it, `srvSegmentResidualDegTwo`, is PROVED by
  `ord_segmentResidualDegTwo` of the `ord` section below, which also proves
  `srvSegmentNoDegTwo` outright.
* `srv_mem_intactBonds` and `srv_two_le_intactBonds` count the surviving
  bonds from the component of the `M~_zD` endpoint to `M~_zU u Y`,
  `srv_downComponentStays_of_fixedPort` settles the component from a single
  fixed end inside it, and `srv_downComponentStays_of_dichotomy` turns the
  printed case split `srvDownComponentDichotomy` into
  `tc15DownComponentStays`.
* `srv_survives_and_stays` states both survival sentences for one execution.

## The bond from `M~_zU` down into `M~_zD` against the execution

The declarations with the prefix `usv` do for the bond of the printed first
case of page 149 - the bond of `p` itself, running from `M~_zU` down into
`M~_zD` - what the `srv` section does for the bonds from `Y`.  Here the first
printed survival sentence comes out with no remainder at all.

* `usv_eq_of_sameSegment` is the geometric heart.  A serial passage out of
  such a bond would have to happen at one of its two endpoints, by the
  edge-arity clause of `LinePathWellFormed`; a passage at the `M~_zU`
  endpoint hands the whole maximal ov-segment to the `topSegment` clause of
  `Opt1Geometry`, which confines it to `Y u M~_zU`, and a passage at the
  `M~_zD` endpoint hands it to the `bottomSegment` clause, which confines it
  to `Y u V`.  But the `M~_zD` endpoint of the bond is not in `Y u M~_zU`
  and its `M~_zU` endpoint is not in `Y u V`, so neither confinement is
  possible and no passage happens.  Hence `usv_segmentAtoms_subset_pair`:
  the maximal ov-segment of such a bond is the bond itself.
* `usv_parentAtom_kind_c` and `usv_childAtom_kind_c` are the same argument
  read as the printed Definition 8.3(1): both endpoints of such a bond are
  C-atoms, because at an O-atom the serial partner of Definition 3.1(4)
  exists (`exists_serialAt_upper`, `exists_serialAt_lower`) and would extend
  the segment.
* `usv_segmentAtoms_not_mem_cuts` puts the two endpoints out of reach of the
  four named sets of Option 1, through `opt1_upZone_not_mem_cuts` and
  `opt1_downZone_not_mem_cuts`, and `usv_degreeIn_ne_two` puts them out of
  reach of the two printed deg-2 loops: the `M~_zU` endpoint is a C-atom of
  `Y u M~_zU` carrying the bond on a bottom port, so Proposition 12.15(3a)
  leaves it at most one fixed end and degree at least three
  (`usv_three_le_degreeIn_of_bottomPort`), and the `M~_zD` endpoint is a
  C-atom of `Y u V` carrying the bond on a top port, which is
  `srv_three_le_degreeIn_childAtom`.
* `usv_segmentIntact_step`, `usv_segmentIntact_of_reaches`: the printed "each
  cutting in Option 1 (ii) cannot break the maximal ov-segment containing
  `e`" for these bonds, along a whole execution, with NO deg-2 remainder.
  The `Y` bonds reach the same conclusion, but only by the longer route of
  the `ord` section below.
* `usv_upCrossingStays_of_dichotomy` adds the second printed survival
  sentence from the printed case split `usvUpCrossingDichotomy`, the exact
  analogue of `srvDownComponentDichotomy` for these bonds.  It is a step, not
  an end point: `usv_upCrossingSurvives_of_reaches` reaches
  `vacUpCrossingSurvives` for a reachable state through
  `usv_upCrossingDichotomy_of_affected` instead, so that what is assumed
  there is `usvUpCrossingAffected` and not the dichotomy.  Gap 2(d) says why
  that distinction is the whole of the matter.
* `usv_lineCrossesToUpStays_of_reaches` is the same two sentences for the
  ONE bond that the printed first case of page 149 produces, that is
  `usvLineCrossesToUpStays`, again for any reachable state.  This is the
  narrow form of the survival step, and the only form that the entry point of
  the case `zD = z0` asks for.
* `usv_attachedSurvives_iff_isConnection` and
  `usv_fullOneBondPart_empty_of_parts` are not steps of the printed proof at
  all: they are the first two disclosures of gap 2 below, stated as theorems
  so that what the survival hypotheses of this file actually amount to is on
  the record rather than left to the reader.

## The deg-2 clause for the `Y` bonds, closed

The declarations with the prefix `ord` close, for the bonds running from `Y`
down into `M~_zD`, the printed sentence "any deg 2 atoms that are
subsequently cut in Option 1 (ii) must belong to `M~_zD` (resp. `M~_zU`) and
must be O-atom or have two top (resp. bottom) fixed ends", page 149, which
the `srv` section left standing as `srvSegmentResidualDegTwo`.

Exactly HALF of the `usv` geometry transfers, and which half matters.

* `ord_not_oSerialNext_of_parentAtom` is the half that transfers.  A serial
  passage ABOVE such a bond happens at its parent endpoint, which lies in
  `Y` and hence in the zone `Y u M~_zU`, so the `topSegment` clause of
  `Opt1Geometry` confines the whole maximal ov-segment to `Y u M~_zU`, which
  the `M~_zD` endpoint is not in.  Hence `e` is the TOP edge of its segment
  (`ord_reflTransGen_oSerialNext_top`, through the linearity
  `reflTransGen_oSerialNext_total` of `SegmentLinear`) and its parent
  endpoint is a C-atom (`ord_parentAtom_kind_c`).
* THE `bottomSegment` CLAUSE IS THE ONE THAT FAILS TO FIRE, and that is the
  whole difference between the two cases.  For a bond from `M~_zU`,
  `usv_eq_of_sameSegment` rules out a serial passage BELOW it because that
  clause confines the segment to `Y u V`, which the `M~_zU` endpoint is not
  in.  Here the parent endpoint lies in `Y`, and `Y` is part of `Y u V` too,
  so the same step yields no contradiction: the maximal ov-segment of a `Y`
  bond really may run arbitrarily far DOWN through O-atoms of `V`, and
  `usv_segmentAtoms_subset_pair` has no analogue at all.  The interior
  O-atoms that the `srv` section could not handle are therefore genuinely
  there; what closes the gap is that they cannot reach degree two.
* `ord_edgeForm_eq_bond_of_segment_top`: every edge of the segment that
  hangs above an atom is a bond, being either `e` itself or an edge with a
  serial passage above it, which then carries a port on each side.
* `ord_three_le_degreeIn_cAtom` settles the C-atoms of the segment outside
  `Y`.  A C-atom carries only one port of the segment; when that port is a
  bottom one, `ord_eq_parentAtom_of_segment_bottom` makes the atom the
  parent endpoint of `e`, which lies in `Y`.  Otherwise the atom hangs below
  a bond of the segment, and the C-bottom fixed-end clause of Proposition
  12.15(3a) leaves it at most one fixed end, hence degree at least three
  (`srv_three_le_degreeIn_of_topPort`).  The `M~_zD` endpoint of `e` is one
  of these C-atoms, so the `ord` route needs no separate appeal to
  `srv_three_le_degreeIn_childAtom` for it.  That lemma is not thereby dead:
  `usv_degreeIn_ne_two` still uses it, for the `M~_zD` endpoint of a bond
  coming down from `M~_zU`, where no `ord` argument applies.
* `ord_three_le_degreeIn_oAtom` settles the O-atoms, and what closes them is
  Definition 8.2, printed page 68 - the regularity certificate
  `M.IsRegular`, which the execution already carries through
  `opt1_monoInvariant_of_reaches`.  An O-atom of the segment carries a
  serial pair of segment ports (`ord_exists_serial_ports`).  Its top port
  carries a bond, so it is no fixed end while the segment is intact; its
  bottom port carries no fixed end either, because Figure 12 forbids a fixed
  end serial with a bond (`ord_edgeForm_ne_fixed_of_serial_bond`).  The
  remaining two ports are the serial pair of the OTHER particle line, and
  they carry at most ONE fixed end between them
  (`ord_portForm_ne_fixed_of_other_pair`): if their maximal ov-segment is
  intact then Definition 8.2 makes the partner above a fixed end a free end,
  and if it is broken then the simple pair of Definition 8.3(2b) contributes
  one fixed end and one free end, which `Cut.lean` draws on the bottom and
  the top port respectively - the side is that model's convention, and only
  the count of fixed ends is used.  So cutting
  that other line above AND below the atom - the configuration the `srv`
  section could not exclude - cannot leave two fixed ends there.  The atom
  keeps degree at least three and neither deg-2 loop of Option 1 reaches it.
* `ord_segmentNoDegTwo` assembles the three cases into `srvSegmentNoDegTwo`
  for a real execution of Option 1, and `ord_segmentSurvives_of_reaches` and
  `ord_survives_and_stays` are `srv_segmentSurvives_of_reaches` and
  `srv_survives_and_stays` with that hypothesis proved instead of assumed.
  The first printed survival sentence of page 149 now holds for BOTH
  families of bonds with no deg-2 remainder whatsoever.
* `ord_segmentResidualDegTwo` proves `srvSegmentResidualDegTwo` itself, so
  that the definition earlier rounds left behind is discharged and not
  merely bypassed.  The residual does not assume the ov-segment of `e`
  intact in the state it speaks about, but that intactness is not an extra
  assumption: `ord_segmentSurvives_of_reaches` supplies it in every state
  Option 1 reaches from `opt1Start`, so the residual follows at every atom
  of the segment, without even looking at the disjunct that names the
  residual atoms.

## What is NOT proved here

1. The printed case split of page 149 is a hypothesis,
   `vacEntryPathOrLineCrossing`, and so is each of its two alternatives.
   (a) `tc15EntryExitPath` is the alternative in which `p` "intersects a
       unique component `Z` of `M~_(zD:zU)` contained in `Y`", where the
       printed path can leave `p` at an atom outside `M~_zD`.  It carries
       three printed side conditions on the path: that the first atom and
       the last atom lie outside `M~_zD`, and that the path meets `M~_zD`.
       The printed reason the first atom lies outside `M~_zD` is that it
       lies on `p` inside `M~_[zD:z0]` while this alternative has `p`
       meeting `M~_(zD:zU)`, which is a clause of Definition 12.12(3) and
       Proposition 12.13 about `Y`.  The printed reason for meeting `M~_zD`
       is `p /~_z p'` for every thin layer `z > zD`, which is the defining
       clause of `S2`; turning that clause into the non-connectivity
       hypothesis of `tc15_meets_of_not_sameComponent` needs a successor
       thin layer of `zD` inside the printed range `zD < z <= z0` of
       (12.25), which the `ThinLayer` order of Definition 12.8 does not
       supply here.  The printed reason for the last atom lying outside
       `M~_zD` is that the path "in the end reaches `p'` which contains an
       atom in either `M~_(zD:zU)` or `M~_zU`", which selects a particular
       atom of `p'` that the relation `~_zD` does not name.
   (b) `vacLineCrossesToUp` is the alternative in which `p` "does not
       intersect `M~_(zD:zU)`".  There every atom of `p` inside
       `M~_[zD:z0]` lies in `M~_zD`, so the printed path starts inside
       `M~_zD` and the bond that clause (ii) names is the bond of `p`
       itself that leaves `M~_zD`; its other endpoint lies in `M~_zU`,
       because `p` "intersects `M~_zU`" and misses `M~_(zD:zU)` altogether.
       That such a bond of `p` exists is not derived here: the print reads
       it off `p in S3 subset S2 subset S` and the particle line structure
       of `p`, neither of which is formalized in this file.
       `usvLineCrossesToUpStays` is this alternative together with the two
       printed survival sentences of page 149 for THAT one bond, which is
       the form `vac_udConnectionBound_of_lineCrossing` takes; see item 2.
       Of those two sentences `usv_lineCrossesToUpStays_of_reaches`
       discharges only the FIRST for a real execution of Option 1; the
       second it assumes, as `usvUpCrossingAffected`.  What is not derived
       at all is the alternative itself, which stays the hypothesis
       `hcross`.
   Nothing here derives either alternative for a given `p`.  What is proved
   is that each of them, with the survival hypotheses of item 2, yields the
   printed clause (ii) for `p`: `tc15_exists_connection_of_entryExitPath`.
   When `zD` is the highest thin layer below `zU`, so that `zD = z0`, the
   first alternative is empty - `vac_not_entryExitPath_of_eq` - and the
   case split reduces to the second, which is
   `vac_pathOrCrossing_iff_of_eq`; the main theorem then runs through
   `vac_udConnectionBound_of_lineCrossing`, which never mentions a path.
2. The printed survival step enters the main theorem as
   `vacAttachedSurvives`: the two printed sentences "each cutting in Option
   1 (ii) cannot break the maximal ov-segment containing `e`" (printed page
   149) and "this component within `W` must stay in `M_D` instead of being
   included in `M_U`" (printed page 148 ONLY, and there a consequence of
   goodness inside the proof of (3b) - see the verbatim block above), asked
   of the bonds that the printed construction attaches to the line `p` in
   hand.  It runs over both printed cases of page 149, so the
   `M_U` endpoint of such a bond is allowed to lie anywhere in `M~_zU u Y`,
   which is the set the printed sentence "the component `X` has at least one
   bond connecting to `M~_zU u Y`" names.

   THE FIRST DISCLOSURE, and it is the important one.  Those two printed
   sentences are not side conditions here: under the four hypotheses that
   the main theorem carries beside them - `hup`, `hdown`, `hYsub` and
   `zD < zU` - their conjunction for a bond IS `UDMolecule.IsConnection` of
   that bond.  `usv_attachedSurvives_iff_isConnection` proves the
   equivalence outright:

     `vacAttachedSurvives ... p` if and only if every bond attached to `p`
     that runs from `M~_zU u Y` down into `M~_zD` is a UD connection of `U`.

   The conclusion of `tc15_exists_connection_of_entryExitPath` is that SOME
   such bond is a UD connection of `U`.  So in the line-crossing branch the
   statement reads "(for all e, P e implies IsConnection e) and (some e has
   P e), therefore (some e has IsConnection e and clause (ii))": the
   hypothesis is the conclusion, universally quantified, and everything
   the proof does with it is to instantiate it at the witness.  The printed
   sentence being carried is real - "we know that `e` remains a UD
   connection after Option 1", page 149 - but the print ARGUES it, from the
   two sentences before it, while this file assumes it.
   The quantifier is weakened where the file can weaken it.
   `vac_udConnectionBound_of_lineCrossing`, the entry point that the case
   `zD = z0` runs through, no longer takes `vacAttachedSurvives` at all: it
   takes `usvLineCrossesToUpStays`, which asks the two printed sentences of
   the SINGLE bond the printed first case produces for the line in hand.
   That is as close to the printed quantification as this file gets, and it
   is still, by the same equivalence read existentially, the conclusion for
   that one bond.  `tc15_udConnectionBound_of_entryExitPath`, which serves
   both printed cases, still takes the universally quantified form, because
   the path case reaches its bond only through
   `tc15_exists_attached_crossing` and so cannot name it in advance.

   THE SECOND DISCLOSURE.  `vac_attachedSurvives_of_parts` splits
   `vacAttachedSurvives` into the half whose endpoint lies in `Y`, which is
   the pair `tc15SegmentSurvives` and `tc15DownComponentStays`, and the half
   whose endpoint lies in `M~_zU`, which is `vacUpCrossingSurvives`.  Each of
   those three ranges over EVERY bond of its shape, not over the one bond of
   the printed construction, and the two "stays" halves together are strictly
   more than the print says.  `usv_fullOneBondPart_empty_of_parts` proves
   what they amount to: from `tc15DownComponentStays` and
   `vacUpCrossingSurvives`, with `hparent`, `zD < zU` and `hYsub`,

     `M.udFullOneBondPart ... = emptyset`,

   that is, `M_U` is exactly `M_UD n (M~_zU u Y)`.  This erases the second
   half of the printed definition of `M_U`, page 147:

   > "Define `M_U` to be the union of `M~_{zU}` and `Y`, and all the
   > components in `M~_{zD}` that are full (after Option 1) and have exactly
   > one bond connecting to `M~_{zU} u Y`."

   and with it the printed step of page 148 that presupposes such components
   occur, "it must either have 2 bonds connecting to `M_U`, or contain a deg
   3 atom (otherwise it would have been included in `M_U` by the definition
   of `M_U`)".  That is a restriction on the configuration which the print
   does not state, it is not implied by anything printed, and a legitimate
   `M_UD` can violate it.  It is also load-bearing: it is exactly what makes
   the bond of `vacLineCrossesToUp` come out as a UD connection.  Anyone
   reading this file for the printed content of Proposition 12.15(3c) should
   read that theorem first.
   These two halves are how the `srv` and `usv` sections reach the survival
   step at a state an execution of Option 1 reaches - the FIRST printed
   sentence outright from the execution, the SECOND only from the printed
   case split, see (d) - and it is a route through a configuration the
   printed definition of `M_U` does not single out.  What is still not
   proved:

   (a) NOTHING IS LEFT of the deg-2 clause for the `Y` bonds.  Earlier
       rounds carried it as `srvSegmentResidualDegTwo`;
       `ord_segmentNoDegTwo` now proves `srvSegmentNoDegTwo` outright from
       Definition 8.2, so neither `srvSegmentResidualDegTwo` nor
       `srv_segmentNoDegTwo_of_residual` is used by anything.  The `ord`
       section above says how, and says which clause of `Opt1Geometry` fails
       to fire here and why that made the `usv` argument not transfer.
       One thing about the printed proof should be on the record even so.
       The printed sentence of page 149 is itself silent about the
       configuration the earlier round named: it allows the swept deg 2 atom
       to be an O-atom, and it says nothing that would keep such an atom off
       the maximal ov-segment of `e`.  The source does exclude it, one
       remark earlier than this file previously claimed: Remark 8.7(i) on
       printed page 70 reads "any O-atom of deg 2 must not be adjacent to
       any other atom", and every O-atom of the segment carries a bond of
       the segment above it (`ord_edgeForm_eq_bond_of_segment_top`), so no
       such atom has degree two.  The `ord` section proves the same thing
       from the source of Remark 8.7 itself, Definition 8.2 on printed page
       68: an O-atom of the segment has one bond of the segment above it,
       so by Figure 12 the segment edge below it is no fixed end, and the
       other particle line through it can contribute at most one fixed end,
       not two.  So this is a compression in the printed argument, which
       cites the remark it needs elsewhere but not here, and not a gap in
       it.
   (b) The printed sentence "if the component `X` is not affected by the
       cuttings in Option 1 ... then we must have `Z1 subset Y` so `e'` is
       also a UD connection ...; if `X` is affected, then the (possibly new)
       component of `X` containing `n` will contain at least one deg 3 atom
       after Option 1 (cf. Remark 10.6)", for the bonds from `Y`, is carried
       as a hypothesis.  Both of its branches are about the EXIT bond `e'`,
       which gap 3 below explains is not tracked here.  The form carried by
       everything that chains into the file's end points is
       `srvDownComponentAffected`, which says only what the printed
       "affected" MEANS - some atom of the component carries a bond to an
       atom the state no longer holds, the printed "a fixed end is created at
       atoms in `X`" through Remark 8.6(2) - together with the unaffected
       branch's "two bonds to `M~_zU u Y`".
       `srv_downComponentDichotomy_of_affected` derives the printed deg 3
       atom from Remark 10.6, which IS formalized, in
       `Boltzmann/Molecule/Cutting/Remark106.lean`, at the strength that
       remark actually carries: "deg at most 3", not the printed equality.
       `srvDownComponentDichotomy` is that derived form.  What stays assumed
       is the case split itself, in either form.
       `srv_downComponentStays_of_dichotomy` turns the derived form into
       `tc15DownComponentStays`, and `srv_mem_intactBonds` proves the one
       half that needs no `e'`: the printed "the component `X` has at least
       one bond connecting to `M~_zU u Y`", which is `e` itself.
   (c) `usvUpCrossingAffected` and `usvUpCrossingDichotomy` are the same two
       forms of the same printed sentence for the bonds running from `M~_zU`
       down into `M~_zD`, carried for the same reasons, with
       `usv_upCrossingDichotomy_of_affected` between them and
       `usv_upCrossingStays_of_dichotomy` turning the derived form into the
       second half of `vacUpCrossingSurvives`.  The FIRST half of
       `vacUpCrossingSurvives` is not assumed: it is proved outright for any
       state an execution reaches, with no deg-2 remainder, by
       `usv_segmentIntact_of_reaches`; see the `usv` summary above.
   (d) THE THIRD DISCLOSURE, and it is why (b) and (c) name two forms.  At
       an execution, and under nothing but the remaining hypotheses that the
       theorems of the final section already carry, EACH OF THE TWO
       DICHOTOMIES IS EQUIVALENT TO THE CONCLUSION IT PRODUCES.  This is not
       a suspicion; it is compiled, in the scratch probes
       `round10/R10Probe.lean` (`probe_dichotomy_iff`,
       `probe_dichU_iff_isConnection`: `usvUpCrossingDichotomy M C
       fin.remaining` if and only if every bond from `M~_zU` down into
       `M~_zD` is a UD connection of `U`), `round10/R10Probe3.lean`
       (`probe_dichY_iff`: `srvDownComponentDichotomy M C fin.remaining` if
       and only if `tc15DownComponentStays ... fin.remaining`), and
       `round10/R10Probe6.lean` (`probe_run_dichU_iff_isConnection`: the
       same equivalence for the actual `opt1UDMolecule ...` that
       `vac_udConnectionBound_of_opt1Run` concludes about, under that
       theorem's own hypotheses).  The two directions that close the
       apparent slack are `degreeIn b /= 4 -> degreeIn b <= 3`, from
       `degreeIn_add_card_fixedPortsIn`, and `card /= 0`, from
       `srv_mem_intactBonds` / the intactness that
       `usv_segmentIntact_of_reaches` and `ord_segmentSurvives_of_reaches`
       prove of the execution.  A theorem of this file that carried a
       dichotomy ALONGSIDE an execution hypothesis would therefore assume
       exactly its own conclusion, and none does: every such theorem carries
       the affected form instead.  The two predicates stay in the file, and
       exactly four declarations still mention them -
       `srv_downComponentStays_of_dichotomy`,
       `srv_downComponentDichotomy_of_affected`,
       `usv_upCrossingStays_of_dichotomy` and
       `usv_upCrossingDichotomy_of_affected` - none of which carries an
       execution, so for none of them is the equivalence available: without
       the execution the converse direction has no source for `card /= 0`.
       What the affected form buys, precisely.  It IMPLIES the conclusion -
       that is the route taken, and `repair/RepA.lean` compiles it on both
       sides - so the second printed survival sentence still rests here on an
       assumption at least as strong as itself, and this file does NOT derive
       it from the execution.  What the conclusion does not do is imply the
       affected form back.  The obstruction is compiled in
       `repair/RepB.lean`: `degreeIn state b <= 3` is exactly "`b` carries a
       fixed end in `state`", and a fixed end that the molecule ALREADY
       carries survives into every state whose relevant segment is intact,
       so at `state = Finset.univ` - nothing cut anywhere -
       `usvUpCrossingAffected` collapses OUTRIGHT to its counting branch
       (`probe_affectedU_at_univ`), while `usvUpCrossingDichotomy` holds
       there with no constraint on the bond count whenever the `M~_zD`
       endpoints in question carry a fixed end of the molecule itself
       (`probe_dichU_at_univ_of_originalFixedEnd`); the same pair for the `Y`
       side.  Separating the two predicates outright would need a concrete
       molecule of that shape, and gap 11 below records that this
       development builds no concrete instance at all, so the non-implication
       is not proved here either - only its obstruction is exhibited.  The
       residual goal of the converse attempt is recorded in
       `repair/RepBattempt.lean`, which does NOT compile and is not claimed
       to: from `degreeIn fin.remaining b <= 3` one must produce a bond
       neighbour of `b` outside `fin.remaining`, and nothing here does.
       So: the affected form is strictly a hypothesis and not a restatement
       of the conclusion, and it is the printed predicate; but it is an
       assumption that hands the conclusion over, and that is the honest
       description of the second printed survival sentence in this file.
3. Printed clause (iii) - "either `e'` belongs to `p'` or the other endpoint
   of `e'` belongs to a component `Z1` of `M~_(zD:zU)` other than `Z`" - is
   not proved, and neither is the case split "if the component `X` is not
   affected ... then we must have `Z1 subset Y`".  Only the entry bond `e`
   is tracked to its line; after the first exit the walk may re-enter
   `M~_zD`, so the far side of the exit bond is not determined by the first
   exit index.  This costs nothing here, because goodness of `e` comes from
   Proposition 12.15(3b) instead, exactly as the printed proof of (3b)
   already observes.
4. The printed "`p` intersects a unique component `Z` of `M~_(zD:zU)`
   contained in `Y`" and "each `Y` intersects a unique `p`" are the named
   hypotheses `tc15YCapturesLine`, `tc15YComponentClosed` and
   `tc15YMeetsUniqueLine`; they are clauses of Definition 12.12(3) and
   Proposition 12.13 about `Y`, which are not formalized.
5. The printed cycle case is served by `tc15_entryExitPath_of_closed_walk`
   and `tc15_exists_distinct_crossing_of_walk`, but the cycle itself is not
   built: `LineConnectedToCycleWithin` gives a component of positive
   recollision number, and extracting from it a closed walk that never
   leaves an atom by the bond it arrived on is not done anywhere in this
   development.
6. Proposition 12.15(3b)'s third sentence enters as the hypothesis
   `UDMolecule.DownComponentAlternative`, which is what makes every UD
   connection good.  `Option1Run` proves that alternative for the execution
   of Option 1 in the shape `opt1_downComponent_alternative`, but in a form
   that does not close the gap: it reads the components inside the surviving
   part of `M~_zD` rather than inside `M_D`, it counts the bonds to
   `M~_zU u Y` rather than to `M_U`, and its first alternative is "the
   number of surviving bonds to `M~_zU u Y` is not one" rather than "at
   least two".  Ruling out zero is the printed "otherwise it would have been
   cut in Option 1 (iii)", and `opt1_downSet_bond_to_upTarget` proves it
   only for a bond of the uncut molecule; that such a bond survives Option 1
   is not proved anywhere in this development.
7. No module imports this one, so nothing printed is discharged downstream
   by it.  Inside it, `vac_udConnectionBound_of_opt1Run` does now instantiate
   the conclusion at the `M_UD` that `Option1Run` builds, so `hup` and
   `hdown` are discharged there by the two `rfl` lemmas named in the summary.
   What that theorem cannot discharge is `halt`, for the reason gap 6 gives,
   and the inputs of `opt1UDMolecule` itself - the terminating state, the
   three forest facts, and the two one-bond clauses of page 148 in the form
   `ForestUnionUniqueAttachment` - which `Option1Run` assumes and does not
   prove.
8. Two further hypotheses of the main theorem are printed propositions
   carried as assumptions.  `hparent`, that a child never lies in a higher
   thin layer than its parent, is Definition 12.8's refinement of Definition
   3.1(5c).  `RefinedLayers` proves it as
   `Refinement.WellFormed.thinLayer_le_of_parent`, but only for atoms that
   survive the refining, only from a `Refinement.WellFormed`, whose field
   `parent_index_le` is Lemma 12.7(ii) assumed outright and which nothing in
   this repository constructs, and only together with Definition 3.1(5c) in
   the form `data.ParentLayersMonotone`; and `hparent` here is asked of ALL
   atoms, not only of survivors.  It is not a proof either way at an Option-1
   run: there `hparent` is literally the field `Opt1Geometry.parentThin` of
   `Option1Run`, that is, the same assumption made upstream.  `hRemark` is
   Remark 10.5 for the interval `M~_[zD:z0]`, in the form `c1215Remark105` of
   `Prop1215Counting`: two atoms of `M~_[zD:z0]` on one particle line lie in
   one component of `M~_[zD:z0]`.  Neither is proved anywhere in this
   development.
9. Declarations of this file that no chain into
   `tc15_udConnectionBound_of_opt1Reaches` or into
   `vac_udConnectionBound_of_opt1Run` uses.  Those two are the file's end
   points: each concludes `U.UDConnectionBound` from an EXECUTION of Option
   1, and between them they reach the two main theorems and every route this
   file has to their hypotheses that is actually taken.

   An earlier version of this list used "the two main theorems" as its
   criterion and named eleven declarations.  That was not an accurate
   criterion while the two main theorems took survival as a hypothesis: by
   it, the whole of the `srv`, `usv` and `ord` apparatus qualified, some
   eleven hundred lines, because nothing in the file fed that hypothesis.
   The final section is what makes the criterion bite - the survival input
   of both end points is now `vac_attachedSurvives_of_reaches` and
   `usv_lineCrossesToUpStays_of_reaches`, so
   `vac_attachedSurvives_of_parts`, `ord_survives_and_stays`,
   `ord_segmentSurvives_of_reaches`, `ord_segmentNoDegTwo`,
   `usv_upCrossingSurvives_of_reaches`, `usv_segmentIntact_of_reaches`,
   `srv_segmentSurvives_of_reaches`, `srv_downComponentStays_of_dichotomy`,
   `usv_upCrossingStays_of_dichotomy`, `srvDownComponentAffected`,
   `srv_downComponentDichotomy_of_affected`, `usvUpCrossingAffected`,
   `usv_upCrossingDichotomy_of_affected`, `tc15_opt1UDMolecule_up` and
   `tc15_opt1UDMolecule_down`, and everything those rest on, do chain and are
   NOT on the list below.

   The file has 110 declarations; 87 chain into one of the two end points and
   23 do not.  The four `*Affected` declarations moved onto the chain when
   the final section was restated over them, gap 2(d).

   What remains unused is the twenty-three declarations named here.  They are
   kept because each records a printed sentence that the printed proof needs,
   or an alternative route to a hypothesis that is carried instead; none of
   them is used to justify anything claimed above.
   * The printed path alternative and its inputs, which gap 1(a) says are not
     derived: `tc15_exists_partner_of_mem_S3`,
     `tc15_entryExitPath_of_linesConnectedVia`,
     `tc15_entryExitPath_of_sameComponent`, and under it
     `tc15_meets_of_not_sameComponent` and `tc15_sameComponent_of_avoids`.
     The path enters the chain only as the hypothesis
     `vacEntryPathOrLineCrossing`, so nothing calls these.
   * `tc15_exists_distinct_crossing_of_walk` and
     `tc15_entryExitPath_of_closed_walk` serve the printed cycle case, which
     gap 5 says is not built.
   * `vac_not_entryExitPath_of_eq`, `vac_pathOrCrossing_iff_of_eq` and
     `usv_lineCrossesToUp_of_stays` record how the printed case split
     collapses at `zD = z0` and what `usvLineCrossesToUpStays` adds to the
     printed first case.  They relate the two end points to each other; the
     end points do not go through them.
   * `tc15_isConnection_of_crossesAt` is the case `Y` of
     `vac_isConnection_of_upEnd`; the chain goes through the general
     statement instead.
   * `srv_survives_and_stays` is `ord_survives_and_stays` with the deg-2
     clause `srvSegmentNoDegTwo` assumed instead of proved, so the chain
     takes the `ord` version.  Both carry the case split in its affected
     form, for the reason gap 2(d) gives.  For the same reason nothing uses
     `srvSegmentResidualDegTwo`, `srv_segmentNoDegTwo_of_residual`,
     `ord_segmentResidualDegTwo` or, under them,
     `srv_childAtom_mem_bandV`: they are the earlier route through the
     residual, which `ord_segmentNoDegTwo` bypasses and
     `ord_segmentResidualDegTwo` discharges.  The pair therefore records a
     gap that is closed rather than one that is open.
   * `srv_mem_intactBonds`, `srv_two_le_intactBonds` and, under them,
     `srv_two_le_card_of_two_mem` count the surviving bonds from the
     component of the `M~_zD` endpoint to `M~_zU u Y`.  They are the printed
     "the component `X` has at least one bond connecting to `M~_zU u Y`",
     page 149, and they would feed the unaffected branch of the printed case
     split; that branch is assumed here, as the second disjunct of
     `srvDownComponentAffected`, so nothing calls them.
   * `srv_downComponentStays_of_fixedPort` settles a component of `M~_zD`
     off a single fixed end inside it.  It is the printed parenthesis of
     page 148 rather than a step of (3c), and
     `srv_downComponentStays_of_dichotomy` is what the chain uses.
   * `usv_attachedSurvives_iff_isConnection` and
     `usv_fullOneBondPart_empty_of_parts` are the first two disclosures of
     gap 2; the third, gap 2(d), is stated in the header alone, because its
     content is an equivalence that no theorem of this file may carry.
     They are deliberately not used anywhere: their point is to state what
     the survival hypotheses of this file amount to.
   * `ord_parentAtom_kind_c` is the `Y` endpoint of a bond running down into
     `M~_zD` shown to be a C-atom.  It is kept because it is the exact
     analogue of `usv_parentAtom_kind_c`, and because the fact that its
     companion `usv_childAtom_kind_c` has NO analogue here is what makes the
     `Y` case harder than the `M~_zU` case.
10. `zetaU` is free in every theorem of this file, and nothing pins it to
    Definition 12.12(2)'s `zU`.  The two main theorems take `zetaU` as a
    parameter and tie it to the selection data `sel` by the single hypothesis
    `hZU : sel.upper.zetaZero.Lt zetaU`, which places it strictly above the
    printed `z0` and says nothing else; at an execution of Option 1 it is the
    free field `Opt1Setup.zetaU`, and `Opt1Geometry` adds only
    `zetaD.Lt zetaU`.  Definition 12.12(2)'s `zU` IS available - it is
    `Definition1212Upper.zetaU`, and `Definition1212Upper.zetaZero_lt` says
    it satisfies `hZU` - but no hypothesis anywhere in this file asserts
    `zetaU = sel.upper.zetaU`, so any thin layer above `z0` may be used
    instead, and the sets `M_U`, `M_D`, `Y` and `V` that the conclusion
    counts over are all built from that free layer.  The companion `zetaD` is
    tied down, by `hzD : sel.zetaD = some zetaD`; there is no counterpart for
    `zetaU`.  Closing this would need the same kind of identification
    hypothesis as `hzD`, which is not stated here because no printed sentence
    of the passage being formalized supplies it: the print simply writes `zU`
    for the layer Definition 12.12(2) chose.
11. THE CONCLUSION MAY BE EMPTY, AND NOTHING HERE RULES THAT OUT.
    `Definition1212.rhoThird` is a NATURAL NUMBER (`LayerSelection.lean`),
    and `U.UDConnectionBound r` is "some `T ⊆ U.udConnections` with
    `r / 4 <= #T` and every bond of `T` good".  At `r = 0` the empty `T`
    satisfies it, so `U.UDConnectionBound 0` holds of EVERY UD molecule
    whatsoever; the scratch probe `round10/R10Probe5.lean`
    (`probe_udConnectionBound_zero`) compiles that in one line.  Every
    theorem of this file that concludes `U.UDConnectionBound (sel.rhoThird :
    R)` - `tc15_udConnectionBound_of_entryExitPath`,
    `vac_udConnectionBound_of_lineCrossing`,
    `tc15_udConnectionBound_of_opt1Reaches`,
    `vac_udConnectionBound_of_opt1Reaches`,
    `vac_udConnectionBound_of_opt1Run` - therefore says nothing at all at any
    `sel` with `sel.rhoThird = 0`, and no hypothesis of any of them forces
    `0 < sel.rhoThird`.
    Worse, no witness is available either way: NO TERM OF TYPE
    `Definition1212` IS CONSTRUCTED ANYWHERE IN THIS REPOSITORY - the type
    occurs only in binder positions - so no instance of these theorems, with
    a nonzero `rhoThird` or otherwise, exists in this development.  The only
    example incidence structure here, `udExampleIncidence` of
    `UDMolecule.lean`, has one atom and an empty `BondEdge`, which forces
    `c1215S3 = emptyset` through `hcross` and then `sel.rhoThird = 0` through
    `c1215card_S3_ge` of `Prop1215Counting`.  This is NOT a claim that the
    hypotheses are contradictory - no contradiction is known - it is the
    statement that their non-vacuity is unestablished, and that a reader must
    supply both a `Definition1212` and a reason for `rhoThird > 0` before any
    of these conclusions carries content.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Thin layer bookkeeping around `M~_zD` -/

/-- The atoms of `M~_[zD:z0]` outside `M~_zD` are atoms of `M~_(zD:zU)`,
whenever `z0` lies strictly below `zU`.  This is the printed passage from the
interval `M~_[zD:z0]` in which the path runs to the interval `M~_(zD:zU)` in
which the printed component `Z` lives. -/
theorem tc15_sdiff_subset_atomsThinIoo {data : LayerData M}
    (Rf : data.Refinement) {zetaD zetaZero zetaU : ThinLayer data.bounds}
    (h : zetaZero.Lt zetaU) :
    Rf.atomsThinIcc zetaD zetaZero \ Rf.atomsAtThin zetaD ⊆
      Rf.atomsThinIoo zetaD zetaU := by
  intro a ha
  rw [Finset.mem_sdiff, Rf.mem_atomsThinIcc, Rf.mem_atomsAtThin] at ha
  obtain ⟨⟨hdel, hlo, hhi⟩, hnot⟩ := ha
  have hne : Rf.thinLayer a ≠ zetaD := fun hEq => hnot ⟨hdel, hEq⟩
  rw [Rf.mem_atomsThinIoo]
  refine ⟨hdel, ?_, ThinLayer.lt_of_le_of_lt hhi h⟩
  rw [ne_eq, ThinLayer.ext_iff'] at hne
  simp only [ThinLayer.Le] at hlo
  simp only [ThinLayer.Lt]
  omega

/-! ## The printed "this path must enter `zD`" -/

/-- A walk inside `A` that never meets `D` keeps its first and last atoms in
one component of `A \ D`.  Consecutive atoms of a walk are bond-adjacent, and
every atom of this walk lies in `A \ D`. -/
theorem tc15_sameComponent_of_avoids
    {hbond : M.BondOrientationWellFormed} {A D : Finset M.Atom}
    {head : M.Atom} {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hsub : ∀ k : ℕ, k ≤ steps.length → M.eeAtomAt head steps k ∈ A)
    (havoid : ∀ k : ℕ, k ≤ steps.length → M.eeAtomAt head steps k ∉ D)
    (x y : M.AtomIn (A \ D)) (hx : x.1 = head)
    (hy : y.1 = M.eeAtomAt head steps steps.length) :
    M.SameBondComponentWithin (A \ D) x y := by
  refine ee_sameComponent_of_segment (M.eeAtomAt head steps) 0 steps.length
    ?_ ?_ x y ?_ ?_
  · intro k hk
    rw [Nat.zero_add]
    exact Finset.mem_sdiff.mpr ⟨hsub k hk, havoid k hk⟩
  · intro k hk
    rw [Nat.zero_add]
    obtain ⟨_, _, hjoin⟩ := ee_bondWalk_step (hbond := hbond) k head steps
      hwalk hk
    exact ee_bondAdjacent_of_joins hjoin
  · exact hx
  · rw [hy, Nat.zero_add]

/-- **The printed "This path must enter `zD` because `p /~_z p'` for the
layer `z > zD`"**, page 149.

If the first and the last atom of a walk inside `A` are not connected inside
`A \ D`, then the walk meets `D`. -/
theorem tc15_meets_of_not_sameComponent
    {hbond : M.BondOrientationWellFormed} {A D : Finset M.Atom}
    {head : M.Atom} {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hsub : ∀ k : ℕ, k ≤ steps.length → M.eeAtomAt head steps k ∈ A)
    (hstart : head ∉ D)
    (hend : M.eeAtomAt head steps steps.length ∉ D)
    (hsep : ∀ (hx : head ∈ A \ D)
      (hy : M.eeAtomAt head steps steps.length ∈ A \ D),
      ¬ M.SameBondComponentWithin (A \ D) ⟨head, hx⟩
        ⟨M.eeAtomAt head steps steps.length, hy⟩) :
    ∃ k : ℕ, k ≤ steps.length ∧ M.eeAtomAt head steps k ∈ D := by
  by_contra hcon
  push Not at hcon
  have hx : head ∈ A \ D :=
    Finset.mem_sdiff.mpr ⟨hsub 0 (Nat.zero_le _), hstart⟩
  have hy : M.eeAtomAt head steps steps.length ∈ A \ D :=
    Finset.mem_sdiff.mpr ⟨hsub steps.length (Nat.le_refl _), hend⟩
  exact hsep hx hy (tc15_sameComponent_of_avoids hwalk hsub hcon _ _ rfl rfl)

/-! ## The printed first entry and first exit -/

/-- **The printed "Consider the first entry and first exit to `M~_zD`"**,
page 149.

For a walk inside `A` that starts outside `D`, ends outside `D` and meets
`D`, the two bonds traversed at the first entry step and at the first exit
step each have exactly one endpoint in `D`, and those two endpoints lie in
one component of `D`.  The outer endpoint of the entry bond lies in `A \ D`
and is joined to the first atom of the walk inside `A \ D`; the outer
endpoint of the exit bond lies in `A \ D`. -/
theorem tc15_exists_crossing_of_walk
    (hbond : M.BondOrientationWellFormed) {A D : Finset M.Atom}
    {head : M.Atom} {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hsub : ∀ atom ∈ head :: steps.map Prod.snd, atom ∈ A)
    (hstart : head ∉ D)
    (hend : M.eeAtomAt head steps steps.length ∉ D)
    (hmeet : ∃ k : ℕ, k ≤ steps.length ∧ M.eeAtomAt head steps k ∈ D) :
    ∃ (entryBond exitBond : M.BondEdge) (n n' : M.AtomIn D) (m m' : M.Atom),
      M.eeCrossesAt hbond D entryBond n.1 m ∧
        M.eeCrossesAt hbond D exitBond n'.1 m' ∧
        M.SameBondComponentWithin D n n' ∧ m' ∈ A \ D ∧
        ∃ (hm : m ∈ A \ D) (hh : head ∈ A \ D),
          M.SameBondComponentWithin (A \ D) ⟨head, hh⟩ ⟨m, hm⟩ := by
  obtain ⟨i, j, entryBond, exitBond, n, n', hipos, hij, hjlt, _, _, _, _,
    hentry, hexit, hsame, hprefix, _⟩ :=
    ee_exists_crossing_bonds hbond hwalk hstart hend hmeet
  have hm : M.eeAtomAt head steps (i - 1) ∈ A \ D :=
    (ee_crossesAt_mem_sdiff hentry
      (M.ee_atomAt_mem_of_subset hsub (i - 1) (by omega))).2
  have hm' : M.eeAtomAt head steps (j + 1) ∈ A \ D :=
    (ee_crossesAt_mem_sdiff hexit
      (M.ee_atomAt_mem_of_subset hsub (j + 1) (by omega))).2
  have hh : head ∈ A \ D :=
    Finset.mem_sdiff.mpr ⟨M.ee_atomAt_mem_of_subset hsub 0 (by omega),
      hstart⟩
  refine ⟨entryBond, exitBond, n, n', _, _, hentry, hexit, hsame, hm',
    hm, hh, ?_⟩
  exact ee_prefix_sameComponent_outside hbond hwalk hipos (by omega) hprefix
    (fun k hk => M.ee_atomAt_mem_of_subset hsub k hk) ⟨head, hh⟩ _ rfl rfl

/-- **The printed `e /= e'` of the cycle case**, page 149: "using this cycle
within `M~_[zD:z0]` and note that `M~_zD` itself is a forest, we can still
find the `e` and `e'` satisfying (a)-(c) above with `e /= e'`".

The extra hypotheses are the printed reason, that `M~_zD` is a forest, and
that the walk never leaves an atom by the bond it arrived on, which a printed
cycle has because it traverses no bond twice. -/
theorem tc15_exists_distinct_crossing_of_walk
    (hbond : M.BondOrientationWellFormed) {A D : Finset M.Atom}
    (hforest : M.IsForestIn hbond D) {head : M.Atom}
    {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hnoback : M.eeNoBacktrack steps)
    (hsub : ∀ atom ∈ head :: steps.map Prod.snd, atom ∈ A)
    (hstart : head ∉ D)
    (hend : M.eeAtomAt head steps steps.length ∉ D)
    (hmeet : ∃ k : ℕ, k ≤ steps.length ∧ M.eeAtomAt head steps k ∈ D) :
    ∃ (entryBond exitBond : M.BondEdge) (n n' : M.AtomIn D) (m m' : M.Atom),
      entryBond ≠ exitBond ∧ M.eeCrossesAt hbond D entryBond n.1 m ∧
        M.eeCrossesAt hbond D exitBond n'.1 m' ∧
        M.SameBondComponentWithin D n n' ∧ m ∈ A \ D ∧ m' ∈ A \ D := by
  obtain ⟨i, j, entryBond, exitBond, n, n', hipos, hij, hjlt, _, _, _, _,
    hentry, hexit, hsame, hne⟩ :=
    ee_exists_crossing_bonds_of_forest hbond hforest hwalk hnoback hstart
      hend hmeet
  have hm : M.eeAtomAt head steps (i - 1) ∈ A \ D :=
    (ee_crossesAt_mem_sdiff hentry
      (M.ee_atomAt_mem_of_subset hsub (i - 1) (by omega))).2
  have hm' : M.eeAtomAt head steps (j + 1) ∈ A \ D :=
    (ee_crossesAt_mem_sdiff hexit
      (M.ee_atomAt_mem_of_subset hsub (j + 1) (by omega))).2
  exact ⟨entryBond, exitBond, n, n', _, _, hne, hentry, hexit, hsame, hm,
    hm'⟩

/-! ## The printed clause (ii) -/

/-- **Proposition 12.15(3c), printed clause (ii)**, page 148: the UD
connection `e` "either belongs to `p`, or its `M_U` endpoint belongs to a
connected component of `Y` intersecting `p`".

"Belongs to `p`" is read as the paper reads it: the edge `e` is one of the
edges owned by the particle line `p`.  The `M_U` endpoint of a UD connection
is its parent endpoint, by Proposition 12.15(3a)'s clause that no atom of
`M_D` is a parent of any atom of `M_U`. -/
def tc15AttachedTo (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (Y : Finset M.Atom) (e : M.BondEdge) (p : M.Line) : Prop :=
  M.lineOfEdge e.1 = p ∨
    ∃ h : hbond.parentAtom e ∈ Y,
      ∃ a ∈ M.connectedComponentAtomsAt Y ⟨hbond.parentAtom e, h⟩,
        M.AtomOnLine a p

/-- **The printed "each `Y` intersects a unique `p`"**, page 148, carried as
a hypothesis: a connected component of `Y` meets at most one particle line of
the printed set `S`.

This is a clause of Proposition 12.13 and Definition 12.12(3) about `Y`,
neither of which is formalized in this development; footnote 15 of printed
page 148 is the printed proof. -/
def tc15YMeetsUniqueLine (M : RawIncidence) (Y : Finset M.Atom)
    (S : Finset M.Line) : Prop :=
  ∀ (c : M.AtomIn Y) (p q : M.Line), p ∈ S → q ∈ S →
    (∃ a ∈ M.connectedComponentAtomsAt Y c, M.AtomOnLine a p) →
      (∃ b ∈ M.connectedComponentAtomsAt Y c, M.AtomOnLine b q) → p = q

/-- **The printed "`p` ... intersects a unique component `Z` of `M~_(zD:zU)`
contained in `Y`"**, page 149, carried as a hypothesis: every atom of
`M~_(zD:zU)` lying on a particle line of `S` belongs to `Y`. -/
def tc15YCapturesLine (M : RawIncidence) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom) (S : Finset M.Line) : Prop :=
  ∀ p ∈ S, ∀ a ∈ Rf.atomsThinIoo zetaD zetaU, M.AtomOnLine a p → a ∈ Y

/-- **Proposition 12.13**, carried as a hypothesis: `Y` is a union of
connected components of `M~_(zD:zU)`, so a bond of `M~_(zD:zU)` at an atom of
`Y` stays inside `Y`. -/
def tc15YComponentClosed (M : RawIncidence) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Rf.atomsThinIoo zetaD zetaU, M.BondAdjacent a b → b ∈ Y

/-- The parent endpoint of a bond lies on the particle line that owns the
bond, so "`e` belongs to `p`" really places the `M_U` endpoint of `e` on
`p`. -/
theorem tc15_parentAtom_atomOnLine (hbond : M.BondOrientationWellFormed)
    (e : M.BondEdge) : M.AtomOnLine (hbond.parentAtom e) (M.lineOfEdge e.1) :=
  (M.parentVia_atomsOnLine (hbond.parentVia_endpoints e)).1

/-- **The printed "the UD connection obtained for different `p` must be
different (because each `Y` intersects a unique `p`)"**, page 148.

One bond cannot be attached to two different particle lines of `S`: if it
belongs to both, the two lines are the one line owning the bond; and in every
mixed case the component of `Y` at the bond's `M_U` endpoint meets both, so
the printed uniqueness applies. -/
theorem tc15_line_eq_of_attachedTo {hbond : M.BondOrientationWellFormed}
    {Y : Finset M.Atom} {S : Finset M.Line}
    (hY : tc15YMeetsUniqueLine M Y S) {e : M.BondEdge} {p q : M.Line}
    (hp : p ∈ S) (hq : q ∈ S) (hep : tc15AttachedTo M hbond Y e p)
    (heq : tc15AttachedTo M hbond Y e q) : p = q := by
  rcases hep with h₁ | ⟨hY₁, a, ha, hal⟩ <;>
    rcases heq with h₂ | ⟨hY₂, b, hb, hbl⟩
  · exact h₁.symm.trans h₂
  · refine hY ⟨hbond.parentAtom e, hY₂⟩ p q hp hq ⟨hbond.parentAtom e,
      M.anchor_mem_connectedComponentAtomsAt Y _, ?_⟩ ⟨b, hb, hbl⟩
    rw [← h₁]
    exact tc15_parentAtom_atomOnLine hbond e
  · refine (hY ⟨hbond.parentAtom e, hY₁⟩ q p hq hp ⟨hbond.parentAtom e,
      M.anchor_mem_connectedComponentAtomsAt Y _, ?_⟩ ⟨a, ha, hal⟩).symm
    rw [← h₂]
    exact tc15_parentAtom_atomOnLine hbond e
  · exact hY ⟨hbond.parentAtom e, hY₁⟩ p q hp hq ⟨a, ha, hal⟩ ⟨b, hb, hbl⟩

/-! ## Orientation of a bond crossing out of `M~_zD` -/

/-- A bond with one endpoint in `M~_zD` and the other in `M~_(zD:zU)` is
oriented upwards: its child endpoint is the one inside `M~_zD`.

The reason is Definition 12.8's refinement of Definition 3.1(5c), carried
here as `hparent`: a child never lies in a higher thin layer than its
parent. -/
theorem tc15_parentAtom_eq_of_crossesAt
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) {zetaD zetaU : ThinLayer data.bounds}
    (hparent : ∀ d u : M.Atom, M.Parent d u →
      (Rf.thinLayer u).Le (Rf.thinLayer d))
    {e : M.BondEdge} {n m : M.Atom}
    (hcross : M.eeCrossesAt hbond (Rf.atomsAtThin zetaD) e n m)
    (hm : m ∈ Rf.atomsThinIoo zetaD zetaU) :
    hbond.parentAtom e = m ∧ hbond.childAtom e = n := by
  obtain ⟨hn, _, hjoin⟩ := hcross
  rw [Rf.mem_atomsAtThin] at hn
  rw [Rf.mem_atomsThinIoo] at hm
  rcases hjoin with ⟨hpar, hchi⟩ | ⟨hpar, hchi⟩
  · exfalso
    have hP : M.Parent n m := by
      rw [← hpar, ← hchi]
      exact ⟨e.1, hbond.parentVia_endpoints e⟩
    have hle := hparent n m hP
    rw [hn.2] at hle
    exact ThinLayer.lt_irrefl zetaD (ThinLayer.lt_of_lt_of_le hm.2.1 hle)
  · exact ⟨hpar, hchi⟩

/-! ## The entry bond is attached to the printed particle line -/

/-- **The printed clause (ii) for the first entry bond**, page 149.

For a walk inside `M~_[zD:z0]` that starts at an atom of `p` outside
`M~_zD`, ends outside `M~_zD` and meets `M~_zD`, the bond traversed at the
first entry step has its child endpoint in `M~_zD`, its parent endpoint in
`Y`, and that parent endpoint lies in a component of `Y` that meets `p`. -/
theorem tc15_exists_attached_crossing
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    {Rf : data.Refinement} {zetaD zetaZero zetaU : ThinLayer data.bounds}
    {Y : Finset M.Atom} {p : M.Line} (hZU : zetaZero.Lt zetaU)
    (hcapture : ∀ a ∈ Rf.atomsThinIoo zetaD zetaU, M.AtomOnLine a p → a ∈ Y)
    (hYclosed : tc15YComponentClosed M Rf zetaD zetaU Y)
    (hparent : ∀ d u : M.Atom, M.Parent d u →
      (Rf.thinLayer u).Le (Rf.thinLayer d))
    {head : M.Atom} {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hsub : ∀ atom ∈ head :: steps.map Prod.snd,
      atom ∈ Rf.atomsThinIcc zetaD zetaZero)
    (hhead : M.AtomOnLine head p)
    (hstart : head ∉ Rf.atomsAtThin zetaD)
    (hend : M.eeAtomAt head steps steps.length ∉ Rf.atomsAtThin zetaD)
    (hmeet : ∃ k : ℕ, k ≤ steps.length ∧
      M.eeAtomAt head steps k ∈ Rf.atomsAtThin zetaD) :
    ∃ e : M.BondEdge, hbond.childAtom e ∈ Rf.atomsAtThin zetaD ∧
      hbond.parentAtom e ∈ Y ∧ tc15AttachedTo M hbond Y e p := by
  obtain ⟨e, _, n, _, m, _, hentry, _, _, _, hm, hh, hconn⟩ :=
    tc15_exists_crossing_of_walk hbond hwalk hsub hstart hend hmeet
  have hIoo := tc15_sdiff_subset_atomsThinIoo Rf (zetaD := zetaD)
    (zetaU := zetaU) hZU
  have hmIoo : m ∈ Rf.atomsThinIoo zetaD zetaU := hIoo hm
  have hhIoo : head ∈ Rf.atomsThinIoo zetaD zetaU := hIoo hh
  have hheadY : head ∈ Y := hcapture head hhIoo hhead
  have hconnIoo : M.SameBondComponentWithin (Rf.atomsThinIoo zetaD zetaU)
      ⟨head, hhIoo⟩ ⟨m, hmIoo⟩ :=
    M.forestUnion_sameBondComponentWithin_mono hIoo hconn
  have hmY : m ∈ Y :=
    (M.opt1_mem_of_sameBondComponent hYclosed hconnIoo).mp hheadY
  have hconnY : M.SameBondComponentWithin Y ⟨head, hheadY⟩ ⟨m, hmY⟩ :=
    M.opt1_sameBondComponent_restrict hYclosed hconnIoo hheadY hmY
  obtain ⟨hpar, hchi⟩ :=
    tc15_parentAtom_eq_of_crossesAt hbond Rf hparent hentry hmIoo
  refine ⟨e, ?_, ?_, Or.inr ?_⟩
  · rw [hchi]
    exact n.2
  · rw [hpar]
    exact hmY
  · refine ⟨by rw [hpar]; exact hmY, head, ?_, hhead⟩
    rw [M.mem_connectedComponentAtomsAt]
    refine ⟨hheadY, ?_⟩
    have hsymm : M.SameBondComponentWithin Y ⟨m, hmY⟩ ⟨head, hheadY⟩ :=
      Relation.EqvGen.symm _ _ hconnY
    have hcast : (⟨hbond.parentAtom e, by rw [hpar]; exact hmY⟩ :
        M.AtomIn Y) = ⟨m, hmY⟩ := Subtype.ext hpar
    rw [hcast]
    exact hsymm

/-! ## The entry bond is a UD connection -/

/-- The parent endpoint of a bond lies on the maximal ov-segment of that
bond, so a cut that keeps the segment keeps the endpoint. -/
theorem tc15_parentAtom_mem_segmentAtoms
    (hbond : M.BondOrientationWellFormed) (e : M.BondEdge) :
    hbond.parentAtom e ∈ M.segmentAtoms e.1 := by
  have h := M.portAtom_mem_segmentAtoms (hbond.portOnSide e .bottom)
  rw [hbond.portEdge_portOnSide e .bottom] at h
  exact h

/-- The child endpoint of a bond lies on the maximal ov-segment of that
bond. -/
theorem tc15_childAtom_mem_segmentAtoms
    (hbond : M.BondOrientationWellFormed) (e : M.BondEdge) :
    hbond.childAtom e ∈ M.segmentAtoms e.1 := by
  have h := M.portAtom_mem_segmentAtoms (hbond.portOnSide e .top)
  rw [hbond.portEdge_portOnSide e .top] at h
  exact h

/-- **The printed "`e` remains a UD connection after Option 1"**, page 149,
for both printed cases.

A bond whose parent endpoint lies in `M~_zU u Y` - the set of the printed
"the component `X` has at least one bond connecting to `M~_zU u Y`" - and
whose child endpoint lies in `M~_zD` is a UD connection of the molecule
`M_UD` left by Option 1, as soon as its maximal ov-segment is intact there
and its child endpoint was not swept into `M_U` with a full one-bond
component of `M~_zD`.  Those two provisos are the printed survival
sentences; everything else is read off the definitions of `M_U` and `M_D`.

The cut state `state` is a free variable: nothing here ties it to a run of
Option 1. -/
theorem vac_isConnection_of_upEnd
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {Rf : data.Refinement} {zetaD zetaU : ThinLayer data.bounds}
    {Y state : Finset M.Atom} {U : M.UDMolecule hbond}
    (hup : U.up = M.udUpSet hbond Rf zetaD zetaU Y state)
    (hdown : U.down = M.udDownSet hbond Rf zetaD zetaU Y state)
    (hYsub : Y ⊆ Rf.atomsThinIoo zetaD zetaU) (hlt : zetaD.Lt zetaU)
    {e : M.BondEdge}
    (hchild : hbond.childAtom e ∈ Rf.atomsAtThin zetaD)
    (hmU : hbond.parentAtom e ∈ Rf.atomsAtThin zetaU ∪ Y)
    (hintact : M.SegmentIntact state e.1)
    (hstay : hbond.childAtom e ∉ M.udFullOneBondPart hbond
      (state ∩ Rf.atomsAtThin zetaD) (Rf.atomsAtThin zetaU ∪ Y) state) :
    U.IsConnection e := by
  have hcarrier : U.carrier = state := by
    rw [UDMolecule.carrier, hup, hdown,
      M.ud_udUpSet_union_udDownSet hbond Rf zetaD zetaU Y state]
  have hpstate : hbond.parentAtom e ∈ state :=
    hintact (tc15_parentAtom_mem_segmentAtoms hbond e)
  have hcstate : hbond.childAtom e ∈ state :=
    hintact (tc15_childAtom_mem_segmentAtoms hbond e)
  have hthin : Rf.thinLayer (hbond.childAtom e) = zetaD :=
    ((Rf.mem_atomsAtThin _ _).mp hchild).2
  refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
  · rw [hcarrier]
    exact hintact
  · rw [hup, udUpSet]
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpstate, hmU⟩)
  · rw [hdown, udDownSet, Finset.mem_sdiff]
    refine ⟨hcstate, ?_⟩
    rw [udUpSet, Finset.mem_union]
    rintro (hmem | hmem)
    · rw [Finset.mem_inter, Finset.mem_union] at hmem
      rcases hmem.2 with hU | hYmem
      · rw [Rf.mem_atomsAtThin] at hU
        have hEq : zetaD = zetaU := by rw [← hthin, hU.2]
        rw [hEq] at hlt
        exact ThinLayer.lt_irrefl zetaU hlt
      · have hIoo := hYsub hYmem
        rw [Rf.mem_atomsThinIoo, hthin] at hIoo
        exact ThinLayer.lt_irrefl zetaD hIoo.2.1
    · exact hstay hmem

/-- **The printed "`e` remains a UD connection after Option 1"**, page 149,
in the printed case in which the `M_U` endpoint of `e` lies in `Y`: the first
entry bond of the printed path, whose outer endpoint the printed clause (ii)
places in the component `Z` of `M~_(zD:zU)`, and `Z` is contained in `Y`. -/
theorem tc15_isConnection_of_crossesAt
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {Rf : data.Refinement} {zetaD zetaU : ThinLayer data.bounds}
    {Y state : Finset M.Atom} {U : M.UDMolecule hbond}
    (hup : U.up = M.udUpSet hbond Rf zetaD zetaU Y state)
    (hdown : U.down = M.udDownSet hbond Rf zetaD zetaU Y state)
    (hYsub : Y ⊆ Rf.atomsThinIoo zetaD zetaU) (hlt : zetaD.Lt zetaU)
    {e : M.BondEdge}
    (hchild : hbond.childAtom e ∈ Rf.atomsAtThin zetaD)
    (hmY : hbond.parentAtom e ∈ Y)
    (hintact : M.SegmentIntact state e.1)
    (hstay : hbond.childAtom e ∉ M.udFullOneBondPart hbond
      (state ∩ Rf.atomsAtThin zetaD) (Rf.atomsAtThin zetaU ∪ Y) state) :
    U.IsConnection e :=
  vac_isConnection_of_upEnd hup hdown hYsub hlt hchild
    (Finset.mem_union_right _ hmY) hintact hstay

/-! ## The injection from `S3` into the set of UD connections -/

/-- **The printed counting step of page 148**: "the UD connection obtained
for different `p` must be different (because each `Y` intersects a unique
`p`)".

A choice of one UD connection attached to each line of `S3` is injective on
`S3`, so there are at least `|S3|` UD connections. -/
theorem tc15_card_le_card_udConnections {hbond : M.BondOrientationWellFormed}
    (U : M.UDMolecule hbond) {Y : Finset M.Atom} {S3 S : Finset M.Line}
    (hsub : S3 ⊆ S) (hY : tc15YMeetsUniqueLine M Y S)
    (hclaim : ∀ p ∈ S3, ∃ e : M.BondEdge, U.IsConnection e ∧
      tc15AttachedTo M hbond Y e p) :
    S3.card ≤ U.udConnections.card := by
  classical
  rcases S3.eq_empty_or_nonempty with hempty | ⟨p₀, hp₀⟩
  · rw [hempty]
    exact Nat.zero_le _
  obtain ⟨e₀, _, _⟩ := hclaim p₀ hp₀
  haveI : Nonempty M.BondEdge := ⟨e₀⟩
  choose! f hf hf' using hclaim
  refine Finset.card_le_card_of_injOn f (fun q hq => ?_) ?_
  · exact (U.ud_mem_udConnections (f q)).mpr (hf q hq)
  · intro q₁ h₁ q₂ h₂ hEq
    rw [Finset.mem_coe] at h₁ h₂
    refine tc15_line_eq_of_attachedTo hY (hsub h₁) (hsub h₂) (hf' q₁ h₁) ?_
    rw [hEq]
    exact hf' q₂ h₂

/-- A quarter of `rho'''` is at most eight tenths of it, since `rho'''` is a
cardinality and hence nonnegative. -/
theorem tc15_quarter_le_of_eight_tenths {r c : ℕ}
    (h : (8 / 10 : ℝ) * (r : ℝ) ≤ (c : ℝ)) : (r : ℝ) / 4 ≤ (c : ℝ) := by
  refine le_trans ?_ h
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg r)

/-- **Proposition 12.15(3c) from the printed claim**, page 148: "Once this is
proved, is follows from (ii) that the UD connection obtained for different
`p` must be different (because each `Y` intersects a unique `p`), so the
desired result (3c) follows from (i)."

Clause (i) is supplied by Proposition 12.15(3b)'s third sentence, exactly as
the printed proof of (3b) already observes: once each component of `M_D` has
two bonds to `M_U` or a deg 3 atom, EVERY UD connection is good. -/
theorem tc15_udConnectionBound_of_attached
    {hbond : M.BondOrientationWellFormed} {U : M.UDMolecule hbond}
    (halt : U.DownComponentAlternative) {Y : Finset M.Atom}
    {S3 S : Finset M.Line} (hsub : S3 ⊆ S)
    (hY : tc15YMeetsUniqueLine M Y S)
    (hclaim : ∀ p ∈ S3, ∃ e : M.BondEdge, U.IsConnection e ∧
      tc15AttachedTo M hbond Y e p)
    {rhoThird : ℝ} (hrho : rhoThird / 4 ≤ (S3.card : ℝ)) :
    U.UDConnectionBound rhoThird :=
  UDMolecule.ud_udConnectionBound_of_downComponentAlternative halt
    (le_trans hrho
      (Nat.cast_le.mpr (tc15_card_le_card_udConnections U hsub hY hclaim)))

/-! ## The printed path, and the survival sentences -/

/-- **The printed path of page 149** together with the two printed sentences
that place its ends: "we consider a path going from an atom on `p` to an atom
on `p'` within `M~_[zD:z0]`.  This path must enter `zD` ...; moreover, it
must then exit `zD` ...".

The walk carries the bond it traverses at every step, so the first entry bond
below is the bond identity the path actually used. -/
def tc15EntryExitPath (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaZero : ThinLayer data.bounds)
    (p : M.Line) : Prop :=
  ∃ (head : M.Atom) (steps : List (M.BondEdge × M.Atom)),
    M.eeIsBondWalk hbond head steps ∧
      (∀ atom ∈ head :: steps.map Prod.snd,
        atom ∈ Rf.atomsThinIcc zetaD zetaZero) ∧
      M.AtomOnLine head p ∧ head ∉ Rf.atomsAtThin zetaD ∧
      M.eeAtomAt head steps steps.length ∉ Rf.atomsAtThin zetaD ∧
      ∃ k : ℕ, k ≤ steps.length ∧
        M.eeAtomAt head steps k ∈ Rf.atomsAtThin zetaD

/-- **The printed "each cutting in Option 1 (ii) cannot break the maximal
ov-segment containing `e`"**, page 149, carried as a hypothesis for the bonds
that run from `Y` down into `M~_zD`. -/
def tc15SegmentSurvives (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD : ThinLayer data.bounds)
    (Y state : Finset M.Atom) : Prop :=
  ∀ e : M.BondEdge, hbond.parentAtom e ∈ Y →
    hbond.childAtom e ∈ Rf.atomsAtThin zetaD → M.SegmentIntact state e.1

/-- **The printed "this component within `W` must stay in `M_D` instead of
being included in `M_U`"**, page 148, carried as a hypothesis: the `M~_zD`
endpoint of such a bond is not swept into `M_U` with a full one-bond
component of `M~_zD`. -/
def tc15DownComponentStays (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y state : Finset M.Atom) : Prop :=
  ∀ e : M.BondEdge, hbond.parentAtom e ∈ Y →
    hbond.childAtom e ∈ Rf.atomsAtThin zetaD →
      hbond.childAtom e ∉ M.udFullOneBondPart hbond
        (state ∩ Rf.atomsAtThin zetaD) (Rf.atomsAtThin zetaU ∪ Y) state

/-! ## The printed case split of page 149 -/

/-- **The printed first case of page 149**: `p` "does not intersect
`M~_(zD:zU)`".

In that case every atom of `p` inside `M~_[zD:z0]` lies in `M~_zD`, because
`M~_[zD:z0]` outside `M~_zD` is part of `M~_(zD:zU)` whenever `z0 < zU`,
which is `tc15_sdiff_subset_atomsThinIoo`.  So the printed path starts
inside `M~_zD`, and the bond that the printed clause (ii) names is the bond
of `p` itself that leaves `M~_zD`: its other endpoint lies in `M~_zU`, since
`p` "intersects `M~_zU`" and misses `M~_(zD:zU)` altogether.  This predicate
names that bond. -/
def vacLineCrossesToUp (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (p : M.Line) : Prop :=
  ∃ e : M.BondEdge, M.lineOfEdge e.1 = p ∧
    hbond.childAtom e ∈ Rf.atomsAtThin zetaD ∧
      hbond.parentAtom e ∈ Rf.atomsAtThin zetaU

/-- **The printed case split of page 149**, verbatim:

> "Since `p in S3 subset S2 subset S` and `p' not in S1`, we know that `p`
> intersects `M~_zU`, and either does not intersect `M~_(zD:zU)`, or
> intersects a unique component `Z` of `M~_(zD:zU)` contained in `Y`"

In the second alternative the printed path can leave `p` at an atom of
`M~_(zD:zU)`, which is `tc15EntryExitPath`; in the first it cannot, and what
the printed clause (ii) delivers is the bond of `p` running from `M~_zD` to
`M~_zU`, which is `vacLineCrossesToUp`.  Both alternatives deliver the
printed clause (ii), the second through its second half and the first
through its first half "`e` belongs to `p`". -/
def vacEntryPathOrLineCrossing (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaZero zetaU : ThinLayer data.bounds)
    (p : M.Line) : Prop :=
  tc15EntryExitPath M hbond Rf zetaD zetaZero p ∨
    vacLineCrossesToUp M hbond Rf zetaD zetaU p

/-- When the printed interval `M~_[zD:z0]` collapses, that is when `z0 = zD`,
the printed path alternative is empty: every atom of `M~_[zD:zD]` lies in
`M~_zD`, while `tc15EntryExitPath` asks the first atom of its walk to lie
outside `M~_zD`.

This is why the printed first case has to be carried as well.  Definition
12.12(3) asks only `zD <= z0` of the thin layer it selects, so `zD = z0` is
allowed, and there the whole construction rests on that case. -/
theorem vac_not_entryExitPath_of_eq (hbond : M.BondOrientationWellFormed)
    {data : LayerData M} (Rf : data.Refinement)
    (zetaD : ThinLayer data.bounds) (p : M.Line) :
    ¬ tc15EntryExitPath M hbond Rf zetaD zetaD p := by
  rintro ⟨head, steps, -, hmem, -, hstart, -, -⟩
  have hh := hmem head List.mem_cons_self
  rw [Rf.mem_atomsThinIcc] at hh
  exact hstart ((Rf.mem_atomsAtThin _ _).mpr
    ⟨hh.1, ThinLayer.le_antisymm hh.2.2 hh.2.1⟩)

/-- In the case `zD = z0` the printed case split is exactly its first
alternative: the bond of `p` running from `M~_zD` to `M~_zU`. -/
theorem vac_pathOrCrossing_iff_of_eq (hbond : M.BondOrientationWellFormed)
    {data : LayerData M} (Rf : data.Refinement)
    (zetaD zetaU : ThinLayer data.bounds) (p : M.Line) :
    vacEntryPathOrLineCrossing M hbond Rf zetaD zetaD zetaU p ↔
      vacLineCrossesToUp M hbond Rf zetaD zetaU p := by
  constructor
  · rintro (hwalk | hcross)
    · exact absurd hwalk (vac_not_entryExitPath_of_eq hbond Rf zetaD p)
    · exact hcross
  · exact Or.inr

/-- **The two printed survival sentences of page 149**, carried for the
bonds that the printed construction attaches to one particle line `p`.

A bond of the printed construction runs from `M~_zU u Y` down into `M~_zD`
and satisfies the printed clause (ii) for `p`; this predicate asks of every
such bond that its maximal ov-segment survive Option 1 ("each cutting in
Option 1 (ii) cannot break the maximal ov-segment containing `e`") and that
its `M~_zD` endpoint not be swept into `M_U` with a full one-bond component
of `M~_zD` ("this component within `W` must stay in `M_D` instead of being
included in `M_U`").

DISCLOSURE.  These are not two side conditions on the way to the conclusion:
they ARE the conclusion.  Under the hypotheses that the main theorem carries
beside this one - `hup`, `hdown`, `hYsub` and `zD < zU` - the conjunction of
the two is exactly `UDMolecule.IsConnection` of the bond, so this predicate
is equivalent to "every bond attached to `p` running from `M~_zU u Y` down
into `M~_zD` is a UD connection of `U`", while
`tc15_exists_connection_of_entryExitPath` concludes that SOME such bond is.
`usv_attachedSurvives_iff_isConnection` proves that equivalence; gap 2 of the
header spells out what it costs.  The narrower
`usvLineCrossesToUpStays` asks the same two sentences of the one bond that
the printed first case of page 149 produces, which is what
`vac_udConnectionBound_of_lineCrossing` takes instead of this. -/
def vacAttachedSurvives (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y state : Finset M.Atom) (p : M.Line) : Prop :=
  ∀ e : M.BondEdge, tc15AttachedTo M hbond Y e p →
    hbond.parentAtom e ∈ Rf.atomsAtThin zetaU ∪ Y →
      hbond.childAtom e ∈ Rf.atomsAtThin zetaD →
        M.SegmentIntact state e.1 ∧
          hbond.childAtom e ∉ M.udFullOneBondPart hbond
            (state ∩ Rf.atomsAtThin zetaD) (Rf.atomsAtThin zetaU ∪ Y) state

/-- The two printed survival sentences of page 149 for the bonds running
from `M~_zU` down into `M~_zD`, which are the ones the printed first case
produces.

Of the two halves, `usv_upCrossingSurvives_of_reaches` discharges the FIRST
from a real execution of Option 1 and ASSUMES the second.  The first needs
nothing beyond the execution: `usv_segmentAtoms_subset_pair` shows that the
maximal ov-segment of such a bond is the bond itself, because a serial
passage at either endpoint would hand the whole segment to one of the two
ov-segment clauses of `Opt1Geometry` and confine it to a set that the other
endpoint misses.  The second half is the printed case split, and what that
theorem carries for it is `usvUpCrossingAffected`, not the dichotomy: no
declaration of this file carries a dichotomy alongside an execution, because
at an execution the dichotomy is equivalent to the conclusion it produces.
See gap 2(d).

DISCLOSURE.  Quantified over all bonds of this shape and taken together with
`tc15DownComponentStays`, this predicate makes the set
`M.udFullOneBondPart` empty - `usv_fullOneBondPart_empty_of_parts` - and so
erases the second half of the printed definition of `M_U` on page 147, "and
all the components in `M~_{zD}` that are full (after Option 1) and have
exactly one bond connecting to `M~_{zU} u Y`".  See gap 2 of the header. -/
def vacUpCrossingSurvives (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y state : Finset M.Atom) : Prop :=
  ∀ e : M.BondEdge, hbond.parentAtom e ∈ Rf.atomsAtThin zetaU →
    hbond.childAtom e ∈ Rf.atomsAtThin zetaD →
      M.SegmentIntact state e.1 ∧
        hbond.childAtom e ∉ M.udFullOneBondPart hbond
          (state ∩ Rf.atomsAtThin zetaD) (Rf.atomsAtThin zetaU ∪ Y) state

/-- The survival hypothesis of the printed construction splits along the two
printed cases: the bonds from `Y`, which are `tc15SegmentSurvives` and
`tc15DownComponentStays`, and the bonds from `M~_zU`, which are
`vacUpCrossingSurvives`. -/
theorem vac_attachedSurvives_of_parts {hbond : M.BondOrientationWellFormed}
    {data : LayerData M} {Rf : data.Refinement}
    {zetaD zetaU : ThinLayer data.bounds} {Y state : Finset M.Atom}
    (hseg : tc15SegmentSurvives M hbond Rf zetaD Y state)
    (hstay : tc15DownComponentStays M hbond Rf zetaD zetaU Y state)
    (hcross : vacUpCrossingSurvives M hbond Rf zetaD zetaU Y state)
    (p : M.Line) :
    vacAttachedSurvives M hbond Rf zetaD zetaU Y state p := by
  intro e _ hmU hchild
  rcases Finset.mem_union.mp hmU with hU | hY
  · exact hcross e hU hchild
  · exact ⟨hseg e hY hchild, hstay e hY hchild⟩

/-- The printed path out of the printed relation between two lines: two atoms
of `M~_[zD:z0]` in one component of it, the first on `p`, both outside
`M~_zD`, and not connected inside `M~_(zD:z0]`.  The last clause is the
printed reason "`p /~_z p'` for the layer `z > zD`". -/
theorem tc15_entryExitPath_of_sameComponent
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) {zetaD zetaZero : ThinLayer data.bounds}
    {p : M.Line} {a b : M.Atom}
    (ha : a ∈ Rf.atomsThinIcc zetaD zetaZero)
    (hb : b ∈ Rf.atomsThinIcc zetaD zetaZero) (hap : M.AtomOnLine a p)
    (hsame : M.SameBondComponentWithin (Rf.atomsThinIcc zetaD zetaZero)
      ⟨a, ha⟩ ⟨b, hb⟩)
    (haD : a ∉ Rf.atomsAtThin zetaD) (hbD : b ∉ Rf.atomsAtThin zetaD)
    (hsep : ∀ (ha' : a ∈ Rf.atomsThinIcc zetaD zetaZero \
        Rf.atomsAtThin zetaD)
      (hb' : b ∈ Rf.atomsThinIcc zetaD zetaZero \ Rf.atomsAtThin zetaD),
      ¬ M.SameBondComponentWithin
        (Rf.atomsThinIcc zetaD zetaZero \ Rf.atomsAtThin zetaD)
        ⟨a, ha'⟩ ⟨b, hb'⟩) :
    tc15EntryExitPath M hbond Rf zetaD zetaZero p := by
  obtain ⟨steps, hwalk, hmem, hlast⟩ := ee_reachable_walk_within hbond hsame
  have hlast' : M.eeAtomAt a steps steps.length = b := hlast
  have hend : M.eeAtomAt a steps steps.length ∉ Rf.atomsAtThin zetaD := by
    rw [hlast']
    exact hbD
  refine ⟨a, steps, hwalk, hmem, hap, haD, hend, ?_⟩
  refine tc15_meets_of_not_sameComponent hwalk
    (fun k hk => M.ee_atomAt_mem_of_subset hmem k hk) haD hend ?_
  intro hx hy
  have hy' : b ∈ Rf.atomsThinIcc zetaD zetaZero \ Rf.atomsAtThin zetaD :=
    hlast' ▸ hy
  have hcast : (⟨M.eeAtomAt a steps steps.length, hy⟩ :
      M.AtomIn (Rf.atomsThinIcc zetaD zetaZero \ Rf.atomsAtThin zetaD)) =
        ⟨b, hy'⟩ := Subtype.ext hlast'
  rw [hcast]
  exact hsep hx hy'

/-- The printed cycle case of page 149 supplies its path for free: a closed
walk ends where it started, so the printed "it must then exit `zD`" needs no
separate reason. -/
theorem tc15_entryExitPath_of_closed_walk
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) {zetaD zetaZero : ThinLayer data.bounds}
    {p : M.Line} {head : M.Atom} {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hmem : ∀ atom ∈ head :: steps.map Prod.snd,
      atom ∈ Rf.atomsThinIcc zetaD zetaZero)
    (hhead : M.AtomOnLine head p) (hstart : head ∉ Rf.atomsAtThin zetaD)
    (hclosed : M.eeAtomAt head steps steps.length = head)
    (hmeet : ∃ k : ℕ, k ≤ steps.length ∧
      M.eeAtomAt head steps k ∈ Rf.atomsAtThin zetaD) :
    tc15EntryExitPath M hbond Rf zetaD zetaZero p :=
  ⟨head, steps, hwalk, hmem, hhead, hstart, by rw [hclosed]; exact hstart,
    hmeet⟩

/-! ## The printed `p'` of page 149 -/

/-- **The printed "first assume there exists `p' /= p` and `p' not in S1`
such that `p ~_zD p'`"**, page 149.

A line of `S3` that is not connected to a cycle within `M~_[zD:z0]` has such
a `p'`, by the defining clause of `S3`. -/
theorem tc15_exists_partner_of_mem_S3 {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) {p : M.Line}
    (hp : p ∈ c1215S3 sel zetaD)
    (hnotCycle : ¬ M.LineConnectedToCycleWithin hbond
      (Rf.atomsThinIcc zetaD sel.zetaZero) p) :
    ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ∉ c1215S1 sel ∧ q ≠ p ∧
      M.LinesConnectedVia (Rf.atomsThinIcc zetaD sel.zetaZero) p q := by
  rcases ((c1215mem_S3 sel zetaD p).mp hp).2 with hcycle | hpartner
  · exact absurd hcycle hnotCycle
  · exact hpartner

/-- **The printed "Since `p ~_zD p'`, we consider a path going from an atom
on `p` to an atom on `p'` within `M~_[zD:z0]`"**, page 149.

The printed relation supplies a pair of atoms of `M~_[zD:z0]`, one on each
line, in one component of `M~_[zD:z0]`; the printed side conditions on that
pair - that neither end lies in `M~_zD`, and that the two are not connected
inside `M~_(zD:z0]` - are the hypothesis `hside`.

Two caveats.  `hside` is asked of EVERY such pair, while the print picks one
path ("we consider a path going from an atom on `p` to an atom on `p'`"); the
version for a single chosen pair is `tc15_entryExitPath_of_sameComponent`.
And its clause "the end on `p` does not lie in `M~_zD`" holds only in the
second printed case of page 149, the one in which `p` meets `M~_(zD:zU)`; in
the first case `vacLineCrossesToUp` replaces the path altogether. -/
theorem tc15_entryExitPath_of_linesConnectedVia
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) {zetaD zetaZero : ThinLayer data.bounds}
    {p q : M.Line}
    (hpq : M.LinesConnectedVia (Rf.atomsThinIcc zetaD zetaZero) p q)
    (hside : ∀ (a b : M.Atom) (ha : a ∈ Rf.atomsThinIcc zetaD zetaZero)
      (hb : b ∈ Rf.atomsThinIcc zetaD zetaZero), M.AtomOnLine a p →
        M.AtomOnLine b q →
        M.SameBondComponentWithin (Rf.atomsThinIcc zetaD zetaZero)
          ⟨a, ha⟩ ⟨b, hb⟩ →
        a ∉ Rf.atomsAtThin zetaD ∧ b ∉ Rf.atomsAtThin zetaD ∧
          ∀ (ha' : a ∈ Rf.atomsThinIcc zetaD zetaZero \
              Rf.atomsAtThin zetaD)
            (hb' : b ∈ Rf.atomsThinIcc zetaD zetaZero \
              Rf.atomsAtThin zetaD),
            ¬ M.SameBondComponentWithin
              (Rf.atomsThinIcc zetaD zetaZero \ Rf.atomsAtThin zetaD)
              ⟨a, ha'⟩ ⟨b, hb'⟩) :
    tc15EntryExitPath M hbond Rf zetaD zetaZero p := by
  obtain ⟨a, b, ha, hb, hap, hbq, hsame⟩ := hpq
  obtain ⟨haD, hbD, hsep⟩ := hside a b ha hb hap hbq hsame
  exact tc15_entryExitPath_of_sameComponent hbond Rf ha hb hap hsame haD hbD
    hsep

/-! ## The printed claim for one particle line -/

/-- **The printed clause (ii) in its first half, "it either belongs to
`p`"**, page 148, out of the printed first case of page 149.

In that case the bond of `p` leaving `M~_zD` has its `M_U` endpoint in
`M~_zU`, so it is a UD connection of `M_UD` once the printed survival
sentences hold for it, and it is attached to `p` because `p` owns it. -/
theorem vac_exists_connection_of_lineCrossing
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {Rf : data.Refinement} {zetaD zetaU : ThinLayer data.bounds}
    {Y state : Finset M.Atom} {U : M.UDMolecule hbond}
    (hup : U.up = M.udUpSet hbond Rf zetaD zetaU Y state)
    (hdown : U.down = M.udDownSet hbond Rf zetaD zetaU Y state)
    (hYsub : Y ⊆ Rf.atomsThinIoo zetaD zetaU) (hlt : zetaD.Lt zetaU)
    {p : M.Line}
    (hsurv : vacAttachedSurvives M hbond Rf zetaD zetaU Y state p)
    (hcross : vacLineCrossesToUp M hbond Rf zetaD zetaU p) :
    ∃ e : M.BondEdge, U.IsConnection e ∧ tc15AttachedTo M hbond Y e p := by
  obtain ⟨e, hline, hchild, hpar⟩ := hcross
  have hattach : tc15AttachedTo M hbond Y e p := Or.inl hline
  obtain ⟨hintact, hstay⟩ :=
    hsurv e hattach (Finset.mem_union_left _ hpar) hchild
  exact ⟨e, vac_isConnection_of_upEnd hup hdown hYsub hlt hchild
    (Finset.mem_union_left _ hpar) hintact hstay, hattach⟩

/-- **The printed claim of page 148 for one line `p`**: "after Option 1 ...
there exists a UD connection `e` in `M_UD` such that ... (ii) it either
belongs to `p`, or its `M_U` endpoint belongs to a connected component of `Y`
intersecting `p`".

Both printed cases of page 149 are served, and each serves one half of the
printed clause (ii): the path case puts the `M_U` endpoint of the first
entry bond in a component of `Y` meeting `p`, and the case in which `p`
misses `M~_(zD:zU)` hands over a bond of `p` itself.

Clause (i) is not part of this statement: it is supplied for every UD
connection at once by Proposition 12.15(3b). -/
theorem tc15_exists_connection_of_entryExitPath
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {Rf : data.Refinement} {zetaD zetaZero zetaU : ThinLayer data.bounds}
    {Y state : Finset M.Atom} {U : M.UDMolecule hbond}
    (hup : U.up = M.udUpSet hbond Rf zetaD zetaU Y state)
    (hdown : U.down = M.udDownSet hbond Rf zetaD zetaU Y state)
    (hZU : zetaZero.Lt zetaU) (hDZ : zetaD.Le zetaZero)
    (hYsub : Y ⊆ Rf.atomsThinIoo zetaD zetaU)
    (hYclosed : tc15YComponentClosed M Rf zetaD zetaU Y)
    (hparent : ∀ d u : M.Atom, M.Parent d u →
      (Rf.thinLayer u).Le (Rf.thinLayer d))
    {p : M.Line}
    (hsurv : vacAttachedSurvives M hbond Rf zetaD zetaU Y state p)
    (hcapture : ∀ a ∈ Rf.atomsThinIoo zetaD zetaU, M.AtomOnLine a p → a ∈ Y)
    (hpath : vacEntryPathOrLineCrossing M hbond Rf zetaD zetaZero zetaU p) :
    ∃ e : M.BondEdge, U.IsConnection e ∧ tc15AttachedTo M hbond Y e p := by
  rcases hpath with hwalk | hcross
  · obtain ⟨head, steps, hwalk', hmem, hhead, hstart, hend, hmeet⟩ := hwalk
    obtain ⟨e, hchild, hmY, hattach⟩ :=
      tc15_exists_attached_crossing hbond hZU hcapture hYclosed hparent
        hwalk' hmem hhead hstart hend hmeet
    obtain ⟨hintact, hstay⟩ :=
      hsurv e hattach (Finset.mem_union_right _ hmY) hchild
    exact ⟨e, vac_isConnection_of_upEnd hup hdown hYsub
      (ThinLayer.lt_of_le_of_lt hDZ hZU) hchild
      (Finset.mem_union_right _ hmY) hintact hstay, hattach⟩
  · exact vac_exists_connection_of_lineCrossing hup hdown hYsub
      (ThinLayer.lt_of_le_of_lt hDZ hZU) hsurv hcross

/-! ## The printed first case, with the survival of its own bond -/

/-- **The printed first case of page 149 together with the two printed
survival sentences for the bond it produces.**

`vacLineCrossesToUp` names the bond of `p` that leaves `M~_zD` upwards; the
print then argues, of THAT bond and of no other, that "each cutting in Option
1 (ii) cannot break the maximal ov-segment containing `e`" and that the
component of its `M~_zD` endpoint "must stay in `M_D` instead of being
included in `M_U`".  This predicate is the pair of them for that one bond,
which is as close to the printed quantification as this file gets.

It is weaker than `vacAttachedSurvives`, which asks the same two sentences of
every bond attached to `p`.  It is still, by
`usv_attachedSurvives_iff_isConnection` read for the single bond, the
statement that this bond is a UD connection of `U`; the print derives that
statement, this file assumes it.  Gap 2 of the header says so in full. -/
def usvLineCrossesToUpStays (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y state : Finset M.Atom) (p : M.Line) : Prop :=
  ∃ e : M.BondEdge, M.lineOfEdge e.1 = p ∧
    hbond.childAtom e ∈ Rf.atomsAtThin zetaD ∧
      hbond.parentAtom e ∈ Rf.atomsAtThin zetaU ∧
        M.SegmentIntact state e.1 ∧
          hbond.childAtom e ∉ M.udFullOneBondPart hbond
            (state ∩ Rf.atomsAtThin zetaD) (Rf.atomsAtThin zetaU ∪ Y) state

/-- Forgetting the two survival sentences leaves the printed first case of
page 149, so this predicate really is that case with an extra clause. -/
theorem usv_lineCrossesToUp_of_stays
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {Rf : data.Refinement} {zetaD zetaU : ThinLayer data.bounds}
    {Y state : Finset M.Atom} {p : M.Line}
    (h : usvLineCrossesToUpStays M hbond Rf zetaD zetaU Y state p) :
    vacLineCrossesToUp M hbond Rf zetaD zetaU p := by
  obtain ⟨e, hline, hchild, hpar, -, -⟩ := h
  exact ⟨e, hline, hchild, hpar⟩

/-- **The printed clause (ii) in its first half, "it either belongs to
`p`"**, page 148, out of the printed first case of page 149, with the two
printed survival sentences asked only of the bond that case produces. -/
theorem usv_exists_connection_of_lineCrossing
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {Rf : data.Refinement} {zetaD zetaU : ThinLayer data.bounds}
    {Y state : Finset M.Atom} {U : M.UDMolecule hbond}
    (hup : U.up = M.udUpSet hbond Rf zetaD zetaU Y state)
    (hdown : U.down = M.udDownSet hbond Rf zetaD zetaU Y state)
    (hYsub : Y ⊆ Rf.atomsThinIoo zetaD zetaU) (hlt : zetaD.Lt zetaU)
    {p : M.Line}
    (hcross : usvLineCrossesToUpStays M hbond Rf zetaD zetaU Y state p) :
    ∃ e : M.BondEdge, U.IsConnection e ∧ tc15AttachedTo M hbond Y e p := by
  obtain ⟨e, hline, hchild, hpar, hintact, hstay⟩ := hcross
  exact ⟨e, vac_isConnection_of_upEnd hup hdown hYsub hlt hchild
    (Finset.mem_union_left _ hpar) hintact hstay, Or.inl hline⟩

/-! ## Proposition 12.15(3c) -/

/-- **Proposition 12.15(3c)**, printed page 147, verbatim:

> "(c) Define the set of UD connections to be the set of bonds connecting an
> atom in `M_U` and an atom in `M_D`.  We say two UD connections are
> connected via `M_D`, if the `M_D` endpoints of them belong to the same
> connected component of `M_D`.  Then, there exist at least `(rho'''/4)` many
> UD connections, such that each UD connection is either connected to another
> UD connection via `M_D`, or has its `M_D` endpoint belonging to component
> of `M_D` that contains a deg 3 atom."

The printed proof is carried out from the hypotheses that the gap list of
the header enumerates: the bound on the size of `S3` comes from
`Prop1215Counting`, each line of `S3` yields a UD connection attached to it
by whichever of the two printed cases of page 149 `hpath` supplies for that
line, the attachment makes the map injective, and Proposition 12.15(3b), in
the form `halt`, makes every UD connection good.  Assumed and not proved
here are `halt`, `hRemark`, `hparent`, the four clauses about `Y`, and the
printed case split `hpath` with its survival step `hsurv`. -/
theorem tc15_udConnectionBound_of_entryExitPath
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    {zetaD zetaU : ThinLayer data.bounds} {Y state : Finset M.Atom}
    {U : M.UDMolecule hbond} (halt : U.DownComponentAlternative)
    (hup : U.up = M.udUpSet hbond Rf zetaD zetaU Y state)
    (hdown : U.down = M.udDownSet hbond Rf zetaD zetaU Y state)
    (sel : Definition1212 data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    (hzD : sel.zetaD = some zetaD)
    (hRemark : c1215Remark105 M (Rf.atomsThinIcc zetaD sel.upper.zetaZero))
    (hZU : sel.upper.zetaZero.Lt zetaU)
    (hYsub : Y ⊆ Rf.atomsThinIoo zetaD zetaU)
    (hcapture : tc15YCapturesLine M Rf zetaD zetaU Y sel.upper.lineSet)
    (hYclosed : tc15YComponentClosed M Rf zetaD zetaU Y)
    (hYuniq : tc15YMeetsUniqueLine M Y sel.upper.lineSet)
    (hparent : ∀ d u : M.Atom, M.Parent d u →
      (Rf.thinLayer u).Le (Rf.thinLayer d))
    (hsurv : ∀ p ∈ c1215S3 sel.upper zetaD,
      vacAttachedSurvives M hbond Rf zetaD zetaU Y state p)
    (hpath : ∀ p ∈ c1215S3 sel.upper zetaD,
      vacEntryPathOrLineCrossing M hbond Rf zetaD sel.upper.zetaZero zetaU
        p) :
    U.UDConnectionBound (sel.rhoThird : ℝ) := by
  have hsub : c1215S3 sel.upper zetaD ⊆ sel.upper.lineSet := fun q hq =>
    c1215S2_subset_lineSet sel.upper zetaD
      (c1215S3_subset_S2 sel.upper zetaD hq)
  refine tc15_udConnectionBound_of_attached halt hsub hYuniq
    (fun q hq => ?_) ?_
  · exact tc15_exists_connection_of_entryExitPath hup hdown hZU
      (sel.zetaD_le zetaD hzD) hYsub hYclosed hparent (hsurv q hq)
      (fun a haIoo hal => hcapture q (hsub hq) a haIoo hal) (hpath q hq)
  · exact tc15_quarter_le_of_eight_tenths
      (c1215card_S3_ge sel hK hzD hRemark)

/-- **Proposition 12.15(3c) through the printed first case of page 149**, in
which `p` "does not intersect `M~_(zD:zU)`" and the UD connection attached to
`p` is a bond of `p` itself.

This entry point mentions no path at all, which is exactly what the printed
case split leaves when `zD` is the highest thin layer below `zU`: there
`vac_not_entryExitPath_of_eq` empties the path alternative and
`vac_pathOrCrossing_iff_of_eq` collapses the hypothesis `hpath` of
`tc15_udConnectionBound_of_entryExitPath` to the printed first case, which
`usv_lineCrossesToUp_of_stays` recovers from the hypothesis `hcross` below.

The survival step enters here per line and per bond: `hcross` asks the two
printed survival sentences of page 149 of the ONE bond that the printed first
case produces for each line of `S3`, not of every bond attached to that line,
so `vacAttachedSurvives` is not needed and neither are the hypotheses that
only the path alternative uses - `hparent`, `hcapture` and `hYclosed`.  What
`hcross` asks is still, by `usv_attachedSurvives_iff_isConnection` read for
that single bond, that the bond be a UD connection; gap 2 of the header says
what that costs and what the print argues instead. -/
theorem vac_udConnectionBound_of_lineCrossing
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    {zetaD zetaU : ThinLayer data.bounds} {Y state : Finset M.Atom}
    {U : M.UDMolecule hbond} (halt : U.DownComponentAlternative)
    (hup : U.up = M.udUpSet hbond Rf zetaD zetaU Y state)
    (hdown : U.down = M.udDownSet hbond Rf zetaD zetaU Y state)
    (sel : Definition1212 data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    (hzD : sel.zetaD = some zetaD)
    (hRemark : c1215Remark105 M (Rf.atomsThinIcc zetaD sel.upper.zetaZero))
    (hZU : sel.upper.zetaZero.Lt zetaU)
    (hYsub : Y ⊆ Rf.atomsThinIoo zetaD zetaU)
    (hYuniq : tc15YMeetsUniqueLine M Y sel.upper.lineSet)
    (hcross : ∀ p ∈ c1215S3 sel.upper zetaD,
      usvLineCrossesToUpStays M hbond Rf zetaD zetaU Y state p) :
    U.UDConnectionBound (sel.rhoThird : ℝ) := by
  have hsub : c1215S3 sel.upper zetaD ⊆ sel.upper.lineSet := fun q hq =>
    c1215S2_subset_lineSet sel.upper zetaD
      (c1215S3_subset_S2 sel.upper zetaD hq)
  have hlt : zetaD.Lt zetaU :=
    ThinLayer.lt_of_le_of_lt (sel.zetaD_le zetaD hzD) hZU
  refine tc15_udConnectionBound_of_attached halt hsub hYuniq
    (fun q hq => ?_) ?_
  · exact usv_exists_connection_of_lineCrossing hup hdown hYsub hlt
      (hcross q hq)
  · exact tc15_quarter_le_of_eight_tenths
      (c1215card_S3_ge sel hK hzD hRemark)

/-! ## The UD molecule that Option 1 builds -/

/-- The set `M_U` of the UD molecule that the execution of Option 1 in
`Option1Run` leaves behind is the set `M_U` of Proposition 12.15(3).

This discharges the hypothesis `hup` of the two main theorems and nothing
else.  An `Opt1Setup` carries `zD`, `zU` and `Y` as free fields, so nothing
here identifies them with the layers of Definition 12.12 or with the set of
Proposition 12.13, and no other hypothesis of either theorem is touched. -/
theorem tc15_opt1UDMolecule_up (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (hs : st.stage = .finished)
    (hforestU : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (hforestY : M.IsForestIn C.hbond C.Ycomp)
    (hforestD : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (huniqY : M.ForestUnionUniqueAttachment C.hbond
      (st.remaining ∩ C.Ycomp)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU))
    (huniqA : M.ForestUnionUniqueAttachment C.hbond
      (C.addedPart st.remaining)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU ∪
        st.remaining ∩ C.Ycomp)) :
    (opt1UDMolecule M htop hbottom hgeom hinv hmono hs hforestU hforestY
        hforestD huniqY huniqA).up =
      M.udUpSet C.hbond C.refinement C.zetaD C.zetaU C.Ycomp st.remaining :=
  rfl

/-- The set `M_D` of the UD molecule that the execution of Option 1 in
`Option1Run` leaves behind is the set `M_D` of Proposition 12.15(3). -/
theorem tc15_opt1UDMolecule_down (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (hs : st.stage = .finished)
    (hforestU : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (hforestY : M.IsForestIn C.hbond C.Ycomp)
    (hforestD : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (huniqY : M.ForestUnionUniqueAttachment C.hbond
      (st.remaining ∩ C.Ycomp)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU))
    (huniqA : M.ForestUnionUniqueAttachment C.hbond
      (C.addedPart st.remaining)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU ∪
        st.remaining ∩ C.Ycomp)) :
    (opt1UDMolecule M htop hbottom hgeom hinv hmono hs hforestU hforestY
        hforestD huniqY huniqA).down =
      M.udDownSet C.hbond C.refinement C.zetaD C.zetaU C.Ycomp st.remaining :=
  rfl

/-! ## Option 1 as an execution: what each step removes -/

/-- Removing from a set the part of it that lies in a second set removes the
same atoms as removing the second set outright. -/
theorem srv_sdiff_inter_self (A B : Finset M.Atom) : A \ (A ∩ B) = A \ B := by
  classical
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter, not_and]
  tauto

/-- Every legal step of Definition 12.14, Option 1, removes exactly the atoms
it records: the surviving set of the next configuration is the previous one
minus the recorded set. -/
theorem srv_remaining_eq_sdiff {C : M.Opt1Setup} {st st' : Opt1State M}
    {A : Finset M.Atom} (hstep : M.Opt1Step C st A st') :
    st'.remaining = st.remaining \ A := by
  classical
  cases hstep with
  | detach _ => simp
  | above _ _ _ => exact (srv_sdiff_inter_self st.remaining C.above).symm
  | below _ _ _ => exact (srv_sdiff_inter_self st.remaining C.below).symm
  | outside _ _ _ => exact (srv_sdiff_inter_self st.remaining C.outside).symm
  | sweepCut _ _ _ => exact Finset.erase_eq _ _
  | sweepStop _ _ => simp
  | isolated _ _ _ =>
      exact (srv_sdiff_inter_self st.remaining C.isolated).symm
  | closingCut _ _ _ => exact Finset.erase_eq _ _
  | closingStop _ _ => simp

/-- **Definition 12.14, Option 1, atom by atom.**  Every atom that a legal
step records as cut either lies in one of the four named sets of the printed
steps (i), (ii) and (iii), or is a deg 2 atom removed by one of the two
printed deg-2 loops. -/
theorem srv_cut_mem {C : M.Opt1Setup} {st st' : Opt1State M}
    {A : Finset M.Atom} (hstep : M.Opt1Step C st A st') {a : M.Atom}
    (ha : a ∈ A) :
    a ∈ C.above ∨ a ∈ C.below ∨ a ∈ C.outside ∨ a ∈ C.isolated ∨
      M.degreeIn st.remaining a = 2 := by
  classical
  cases hstep with
  | detach _ => exact absurd ha (Finset.notMem_empty a)
  | above _ _ _ => exact Or.inl (Finset.mem_inter.mp ha).2
  | below _ _ _ => exact Or.inr (Or.inl (Finset.mem_inter.mp ha).2)
  | outside _ _ _ =>
      exact Or.inr (Or.inr (Or.inl (Finset.mem_inter.mp ha).2))
  | @sweepCut n _ _ hdeg =>
      rw [Finset.mem_singleton] at ha
      subst ha
      exact Or.inr (Or.inr (Or.inr (Or.inr hdeg)))
  | sweepStop _ _ => exact absurd ha (Finset.notMem_empty a)
  | isolated _ _ _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_inter.mp ha).2)))
  | @closingCut n _ _ hdeg =>
      rw [Finset.mem_singleton] at ha
      subst ha
      exact Or.inr (Or.inr (Or.inr (Or.inr hdeg)))
  | closingStop _ _ => exact absurd ha (Finset.notMem_empty a)

/-! ## The maximal ov-segment of a bond from `Y` never leaves `Y u V` -/

/-- **The printed "we only cut components not contained in `Y`"**, page 149.

The maximal ov-segment of a bond whose parent endpoint lies in `Y` stays
inside `Y u V`: that bond sits at a BOTTOM port of an atom of `Y`, and the
ov-segment clause of `Opt1Geometry` keeps the whole segment at such a port
inside `Y u V`. -/
theorem srv_segmentAtoms_subset_downZone {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.Ycomp) :
    M.segmentAtoms e.1 ⊆ C.downZone := by
  have hmem : M.portAtom (C.hbond.portOnSide e Side.bottom) ∈ C.downZone :=
    Finset.mem_union_left _ hpar
  have h := hgeom.bottomSegment (C.hbond.portOnSide e Side.bottom) hmem
    (C.hbond.portSide_portOnSide e Side.bottom)
  rwa [C.hbond.portEdge_portOnSide e Side.bottom] at h

/-- Every atom of `Y u V` survives the layer refining of Definition 12.8, so
the initial configuration of Option 1 still contains it. -/
theorem srv_downZone_subset_survivors {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) : C.downZone ⊆ C.refinement.survivors := by
  classical
  intro a ha
  rw [Opt1Setup.downZone, Finset.mem_union] at ha
  rcases ha with hY | hV
  · have hIoo := hgeom.ycomp_subset hY
    rw [C.refinement.mem_atomsThinIoo] at hIoo
    rw [C.refinement.mem_survivors]
    exact hIoo.1
  · have hthin := M.ud_definition1214LayerV_subset C.hbond C.refinement
      C.zetaD C.zetaU C.Ycomp hV
    rw [C.refinement.mem_atomsAtThin] at hthin
    rw [C.refinement.mem_survivors]
    exact hthin.1

/-- **The printed "the component `X` has at least one bond connecting to
`M~_zU u Y`"**, page 149.

A bond from `Y` down into `M~_zD` puts its `M~_zD` endpoint into the set `V`
of Definition 12.14, which is exactly the printed reason the component of that
endpoint "is thus not cut as free in Option 1 (iii)". -/
theorem srv_childAtom_mem_bandV {C : M.Opt1Setup} {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    C.hbond.childAtom e ∈ C.bandV := by
  classical
  rw [Opt1Setup.bandV, definition1214LayerV, M.ud_mem_definition1214V]
  refine ⟨hchild, e, ?_⟩
  rw [M.ud_mem_udBondsBetween]
  exact Or.inr ⟨Finset.mem_union_right _ hpar,
    M.mem_componentOfAtomIn_self _ ⟨C.hbond.childAtom e, hchild⟩⟩

/-! ## The first printed survival sentence along the execution -/

/-- **The printed "each cutting in Option 1 (ii) cannot break the maximal
ov-segment containing `e`"**, page 149, for ONE legal step.

The segment stays inside `Y u V`, which none of the four named sets of Option
1 meets, so the only way a step could break it is by sweeping away one of its
atoms as a deg 2 atom. -/
theorem srv_segmentIntact_step {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge} (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    {st st' : Opt1State M} {A : Finset M.Atom}
    (hstep : M.Opt1Step C st A st')
    (hintact : M.SegmentIntact st.remaining e.1)
    (hdeg : ∀ a ∈ M.segmentAtoms e.1, a ∈ st.remaining →
      M.degreeIn st.remaining a ≠ 2) :
    M.SegmentIntact st'.remaining e.1 := by
  classical
  intro a ha
  have hzone : a ∈ C.downZone :=
    srv_segmentAtoms_subset_downZone hgeom hpar ha
  obtain ⟨hab, hbe, hou, his⟩ := opt1_downZone_not_mem_cuts C hgeom hzone
  rw [srv_remaining_eq_sdiff hstep, Finset.mem_sdiff]
  refine ⟨hintact ha, fun hA => ?_⟩
  rcases srv_cut_mem hstep hA with h | h | h | h | h
  · exact hab h
  · exact hbe h
  · exact hou h
  · exact his h
  · exact hdeg a ha (hintact ha) h

/-- **The printed "each cutting in Option 1 (ii) cannot break the maximal
ov-segment containing `e`"**, page 149, along a whole execution of Option 1. -/
theorem srv_segmentIntact_of_reaches {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.Ycomp) {st fin : Opt1State M}
    (hreach : M.Opt1Reaches C st fin)
    (hdeg : ∀ s : Opt1State M, M.Opt1Reaches C st s →
      M.SegmentIntact s.remaining e.1 →
        ∀ a ∈ M.segmentAtoms e.1, a ∈ s.remaining →
          M.degreeIn s.remaining a ≠ 2)
    (hintact : M.SegmentIntact st.remaining e.1) :
    M.SegmentIntact fin.remaining e.1 := by
  induction hreach with
  | refl => exact hintact
  | tail hab hbc ih =>
      obtain ⟨A, hA⟩ := hbc
      exact srv_segmentIntact_step hgeom hpar hA ih (hdeg _ hab ih)

/-- **The printed "any deg 2 atoms that are subsequently cut in Option 1 (ii)
must belong to `M~_zD` (resp. `M~_zU`) and must be O-atom or have two top
(resp. bottom) fixed ends"**, page 149, carried as a hypothesis in the only
form the survival argument uses it: no atom of the maximal ov-segment of a
bond running from `Y` down into `M~_zD` ever reaches degree two in the course
of Option 1.

The two theorems `srv_degreeIn_eq_four_of_cAtom_Ycomp` and
`srv_three_le_degreeIn_childAtom` below discharge this for the C-atoms of the
segment that lie in `Y` and for the `M~_zD` endpoint of the bond; what is left
is the interior O-atoms of the segment, whose degree the cutting of the OTHER
particle line through them can lower. -/
def srvSegmentNoDegTwo (M : RawIncidence) (C : M.Opt1Setup) : Prop :=
  ∀ e : M.BondEdge, C.hbond.parentAtom e ∈ C.Ycomp →
    C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD →
      ∀ st : Opt1State M, M.Opt1Reaches C (opt1Start C) st →
        M.SegmentIntact st.remaining e.1 →
          ∀ a ∈ M.segmentAtoms e.1, a ∈ st.remaining →
            M.degreeIn st.remaining a ≠ 2

/-- **The first printed survival sentence of page 149 for a real execution of
Option 1**: every bond running from `Y` down into `M~_zD` still has its whole
maximal ov-segment inside the surviving molecule, in every state that Option
1 reaches from `opt1Start` - the zero-step run included, since
`M.Opt1Reaches` is `Relation.ReflTransGen`.

This is `tc15SegmentSurvives`, discharged from the execution modelled in
`Option1Run` and the printed deg-2 clause carried as `srvSegmentNoDegTwo`. -/
theorem srv_segmentSurvives_of_reaches {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) (hdeg : srvSegmentNoDegTwo M C)
    {fin : Opt1State M} (hreach : M.Opt1Reaches C (opt1Start C) fin) :
    tc15SegmentSurvives M C.hbond C.refinement C.zetaD C.Ycomp
      fin.remaining := by
  intro e hpar hchild
  refine srv_segmentIntact_of_reaches hgeom hpar hreach
    (fun s hs hsi => hdeg e hpar hchild s hs hsi) ?_
  intro a ha
  exact srv_downZone_subset_survivors hgeom
    (srv_segmentAtoms_subset_downZone hgeom hpar ha)

/-! ## What the execution already says about the deg-2 clause -/

/-- **The printed "`Y` has no fixed end"**, page 148, in the form the survival
argument needs: a C-atom of `Y` that Option 1 has not yet cut carries no fixed
end at all, so it has degree four and neither deg-2 loop can reach it.

Both fixed-end clauses of Proposition 12.15(3a) are in force at such an atom,
because `Y` lies in both zones `Y u M~_zU` and `Y u V`. -/
theorem srv_degreeIn_eq_four_of_cAtom_Ycomp (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} {st : Opt1State M} (hmono : M.Opt1MonoInvariant C st)
    {a : M.Atom} (hst : a ∈ st.remaining) (hY : a ∈ C.Ycomp)
    (hC : M.atomKind a = .C) : M.degreeIn st.remaining a = 4 := by
  classical
  have hup : a ∈ st.remaining ∩ C.upZone := by
    refine Finset.mem_inter.mpr ⟨hst, ?_⟩
    rw [Opt1Setup.upZone]
    exact Finset.mem_union_left _ hY
  have hdn : a ∈ st.remaining ∩ C.downZone := by
    refine Finset.mem_inter.mpr ⟨hst, ?_⟩
    rw [Opt1Setup.downZone]
    exact Finset.mem_union_left _ hY
  have hempty : M.fixedPortsIn st.remaining a = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [M.mem_fixedPortsIn] at hp
    obtain ⟨hatom, hfix⟩ := hp
    cases hside : M.portSide p with
    | top =>
        refine hmono.noTop p ?_ ?_ hside hfix
        · rw [hatom]; exact hup
        · rw [hatom]; exact hC
    | bottom =>
        refine hmono.noBottom p ?_ ?_ hside hfix
        · rw [hatom]; exact hdn
        · rw [hatom]; exact hC
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining a
  rw [hempty, Finset.card_empty] at hsum
  omega

/-- A C-atom with no bottom fixed end that carries one non-fixed top port has
at most one fixed end, hence degree at least three: the printed "two top fixed
ends" case of the deg-2 clause of page 149 is excluded at it. -/
theorem srv_three_le_degreeIn_of_topPort (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S X : Finset M.Atom} (hmono : M.NoCBottomFixedEndIn S X) {a : M.Atom}
    (haX : a ∈ X) (hC : M.atomKind a = .C) (p : M.Port)
    (hatom : M.portAtom p = a) (hside : M.portSide p = .top)
    (hnf : M.portForm S p ≠ .nonemptyEnd .fixed) : 3 ≤ M.degreeIn S a := by
  classical
  have hpmem : p ∈ M.topPortsAt a := (M.mem_topPortsAt a p).mpr ⟨hatom, hside⟩
  have hsub : M.fixedPortsIn S a ⊆ (M.topPortsAt a).erase p := by
    intro q hq
    rw [M.mem_fixedPortsIn] at hq
    obtain ⟨hqa, hqf⟩ := hq
    have hqtop : M.portSide q = .top := by
      cases hq2 : M.portSide q with
      | top => rfl
      | bottom =>
          refine absurd hqf (hmono q ?_ ?_ hq2)
          · rw [hqa]; exact haX
          · rw [hqa]; exact hC
    refine Finset.mem_erase.mpr ⟨?_, (M.mem_topPortsAt a q).mpr ⟨hqa, hqtop⟩⟩
    intro hEq
    exact hnf (hEq ▸ hqf)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hpmem, M.card_topPortsAt htop a] at hcard
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  omega

/-- **The printed "`e` remains a UD connection after Option 1", read at its
`M~_zD` endpoint**, page 149.

While the maximal ov-segment of `e` is intact the `M~_zD` endpoint of `e`
carries the bond `e` on a top port, so if it is a C-atom of a zone with no
C-bottom fixed end then it has degree at least three and neither deg-2 loop of
Option 1 can cut it. -/
theorem srv_three_le_degreeIn_childAtom (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} {S X : Finset M.Atom}
    (hmono : M.NoCBottomFixedEndIn S X) {e : M.BondEdge}
    (haX : C.hbond.childAtom e ∈ X)
    (hC : M.atomKind (C.hbond.childAtom e) = .C)
    (hintact : M.SegmentIntact S e.1) :
    3 ≤ M.degreeIn S (C.hbond.childAtom e) := by
  have hsegp : M.SegmentIntact S
      (M.portEdge (C.hbond.portOnSide e Side.top)) := by
    rw [C.hbond.portEdge_portOnSide e Side.top]
    exact hintact
  refine srv_three_le_degreeIn_of_topPort M htop hbottom hmono haX hC
    (C.hbond.portOnSide e Side.top) rfl
    (C.hbond.portSide_portOnSide e Side.top) ?_
  rw [M.portForm_of_intact hsegp, C.hbond.portEdge_portOnSide e Side.top,
    e.2]
  exact fun h => EdgeForm.noConfusion h

/-- **What the printed deg-2 clause of page 149 still has to rule out.**

The execution of Option 1 already keeps the two deg-2 loops away from the
atoms of the maximal ov-segment of `e` that lie in `Y` and from the `M~_zD`
endpoint of `e`, whenever those are C-atoms: see
`srv_degreeIn_eq_four_of_cAtom_Ycomp` and `srv_three_le_degreeIn_childAtom`.
What remains of the printed clause "any deg 2 atoms that are subsequently cut
in Option 1 (ii) must belong to `M~_zD` (resp. `M~_zU`) and must be O-atom or
have two top (resp. bottom) fixed ends" is therefore carried here: the
O-atoms of the segment, and its C-atoms outside `Y` other than the `M~_zD`
endpoint of `e`. -/
def srvSegmentResidualDegTwo (M : RawIncidence) (C : M.Opt1Setup) : Prop :=
  ∀ e : M.BondEdge, C.hbond.parentAtom e ∈ C.Ycomp →
    C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD →
      ∀ st : Opt1State M, M.Opt1Reaches C (opt1Start C) st →
        ∀ a ∈ M.segmentAtoms e.1, a ∈ st.remaining →
          (M.atomKind a = .O ∨
              (a ∉ C.Ycomp ∧ a ≠ C.hbond.childAtom e)) →
            M.degreeIn st.remaining a ≠ 2

/-- **The execution of Option 1 discharges the printed deg-2 clause of page
149 at every C-atom of the segment that lies in `Y` and at the `M~_zD`
endpoint of `e`.**

Only the residual atoms are left to the hypothesis: an atom of `Y` that is a
C-atom carries no fixed end at all, and the `M~_zD` endpoint of `e` carries
the bond `e` on a top port while the segment is intact, so both have degree
at least three in every configuration Option 1 passes through. -/
theorem srv_segmentNoDegTwo_of_residual (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C))
    (hres : srvSegmentResidualDegTwo M C) : srvSegmentNoDegTwo M C := by
  classical
  intro e hpar hchild st hreach hintact a ha hst
  have hmono := opt1_monoInvariant_of_reaches M hpath hacyclic hreg htop
    hbottom hgeom hreach hinit
  cases hkind : M.atomKind a with
  | C =>
      by_cases hY : a ∈ C.Ycomp
      · have h4 := srv_degreeIn_eq_four_of_cAtom_Ycomp M htop hbottom hmono
          hst hY hkind
        omega
      · by_cases hne : a = C.hbond.childAtom e
        · subst hne
          have hzone :
              C.hbond.childAtom e ∈ st.remaining ∩ C.downZone := by
            refine Finset.mem_inter.mpr ⟨hst, ?_⟩
            rw [Opt1Setup.downZone]
            exact Finset.mem_union_right _
              (srv_childAtom_mem_bandV hpar hchild)
          have h3 := srv_three_le_degreeIn_childAtom M htop hbottom
            (C := C) hmono.noBottom hzone hkind hintact
          omega
        · exact hres e hpar hchild st hreach a ha hst (Or.inr ⟨hY, hne⟩)
  | O => exact hres e hpar hchild st hreach a ha hst (Or.inl hkind)

/-! ## The second printed survival sentence -/

/-- Two distinct members force a cardinality of at least two. -/
theorem srv_two_le_card_of_two_mem {T : Finset M.BondEdge} {e f : M.BondEdge}
    (he : e ∈ T) (hf : f ∈ T) (hne : e ≠ f) : 2 ≤ T.card :=
  Finset.one_lt_card.mpr ⟨e, he, f, hf, hne⟩

/-- **The printed "the component `X` has at least one bond connecting to
`M~_zU u Y`"**, page 149, in the counted form: the bond `e` itself is one
SURVIVING bond joining the component of its `M~_zD` endpoint to
`M~_zU u Y`. -/
theorem srv_mem_intactBonds {C : M.Opt1Setup} {state : Finset M.Atom}
    {e : M.BondEdge} (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    (hchild : C.hbond.childAtom e ∈ C.downPart state)
    (hintact : M.SegmentIntact state e.1) :
    e ∈ M.udIntactBondsBetween C.hbond state
      (M.componentOfAtomIn (C.downPart state)
        ⟨C.hbond.childAtom e, hchild⟩) C.upTarget := by
  classical
  rw [M.ud_mem_udIntactBondsBetween]
  refine ⟨Or.inr ⟨?_, ?_⟩, hintact⟩
  · rw [Opt1Setup.upTarget]
    exact Finset.mem_union_right _ hpar
  · exact M.mem_componentOfAtomIn_self _ _

/-- A second surviving bond from the component of the `M~_zD` endpoint of `e`
to `M~_zU u Y` gives that component two of them.  This is the printed "`e'` is
also a UD connection that is still connected to `e` via `M_D` even after
Option 1" of page 149, in counted form. -/
theorem srv_two_le_intactBonds {C : M.Opt1Setup} {state : Finset M.Atom}
    {e f : M.BondEdge} (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    (hchild : C.hbond.childAtom e ∈ C.downPart state)
    (hintact : M.SegmentIntact state e.1) (hne : e ≠ f)
    (hf : f ∈ M.udIntactBondsBetween C.hbond state
      (M.componentOfAtomIn (C.downPart state)
        ⟨C.hbond.childAtom e, hchild⟩) C.upTarget) :
    2 ≤ (M.udIntactBondsBetween C.hbond state
      (M.componentOfAtomIn (C.downPart state)
        ⟨C.hbond.childAtom e, hchild⟩) C.upTarget).card :=
  srv_two_le_card_of_two_mem (srv_mem_intactBonds hpar hchild hintact) hf hne

/-- **The printed case split of page 149**, carried as a hypothesis:

> "Moreover, if the component `X` is not affected by the cuttings in Option 1
> (i.e. no atom in `X` is cut, and no fixed end is created at atoms in `X`),
> then we must have `Z1 subset Y` so `e'` is also a UD connection that is
> still connected to `e` via `M_D` even after Option 1; if `X` is affected,
> then the (possibly new) component of `X` containing `n` will contain at
> least one deg 3 atom after Option 1 (cf. Remark 10.6)."

The unaffected branch is read through `srv_two_le_intactBonds`: it supplies a
second surviving bond from the component to `M~_zU u Y`.  The affected branch
is read as the printed deg 3 atom in the component of `n`, with the printed
equality weakened to `at most 3`.  The weakening is forced by the source: the
printed citation for that branch is Remark 10.6, and Remark 10.6 yields only
that the component is not full, since a surviving atom of two broken segments
gains two fixed ends and drops to degree two.  Both uses of this hypothesis
contradict degree four, so `at most 3` is all they need, and the weaker
predicate is the weaker assumption.  `srv_downComponentDichotomy_of_affected`
below discharges this branch outright from `Remark106.lean`. -/
def srvDownComponentDichotomy (M : RawIncidence) (C : M.Opt1Setup)
    (state : Finset M.Atom) : Prop :=
  ∀ e : M.BondEdge, C.hbond.parentAtom e ∈ C.Ycomp →
    ∀ h : C.hbond.childAtom e ∈ C.downPart state,
      (∃ b ∈ M.componentOfAtomIn (C.downPart state)
          ⟨C.hbond.childAtom e, h⟩, M.degreeIn state b ≤ 3) ∨
        2 ≤ (M.udIntactBondsBetween C.hbond state
          (M.componentOfAtomIn (C.downPart state)
            ⟨C.hbond.childAtom e, h⟩) C.upTarget).card

/-- **The second printed survival sentence of page 149.**

Under the printed case split the `M~_zD` endpoint of a bond from `Y` is not
swept into `M_U` with a full one-bond component of `M~_zD`: the affected
branch gives an atom of degree three, which is not four, and the unaffected
branch gives two surviving bonds to `M~_zU u Y`, which is not one.  This is
`tc15DownComponentStays`. -/
theorem srv_downComponentStays_of_dichotomy (M : RawIncidence)
    {C : M.Opt1Setup} {state : Finset M.Atom}
    (hdich : srvDownComponentDichotomy M C state) :
    tc15DownComponentStays M C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
      state := by
  classical
  intro e hpar _ hmem
  obtain ⟨hD, hfull, hcard⟩ :=
    (M.opt1_mem_udFullOneBondPart C.hbond (C.downPart state) C.upTarget state
      (C.hbond.childAtom e)).mp hmem
  rcases hdich e hpar hD with ⟨b, hb, hb3⟩ | h2
  · have h4 := hfull b hb
    omega
  · omega

/-- **The printed case split with its second branch discharged**, for the `Y`
bonds.  The printed sentence splits on whether the component `X` is affected
by the cuttings of Option 1, and cites Remark 10.6 for what happens when it
is.  Here the affected branch says only what "affected" means - some atom of
the component carries a bond to an atom that the state no longer holds, which
is the printed "a fixed end is created at atoms in `X`" through Remark 8.6(2)
- and `srv_downComponentDichotomy_of_affected` derives the degree bound from
`Remark106.lean`.  What stays assumed is the case split, not its conclusion. -/
def srvDownComponentAffected (M : RawIncidence) (C : M.Opt1Setup)
    (state : Finset M.Atom) : Prop :=
  ∀ e : M.BondEdge, C.hbond.parentAtom e ∈ C.Ycomp →
    ∀ h : C.hbond.childAtom e ∈ C.downPart state,
      (∃ x ∈ M.componentOfAtomIn (C.downPart state)
          ⟨C.hbond.childAtom e, h⟩,
            ∃ y : M.Atom, M.BondAdjacent x y ∧ y ∉ state) ∨
        2 ≤ (M.udIntactBondsBetween C.hbond state
          (M.componentOfAtomIn (C.downPart state)
            ⟨C.hbond.childAtom e, h⟩) C.upTarget).card

/-- **Remark 10.6 discharges the affected branch.**  An affected component
contains an atom of degree at most three in the surviving state, by
`r106_exists_degreeIn_le_three_of_bondAdjacent`, which is Remark 10.6 of
printed pages 98-99.  This is the exact strength the remark carries: it
produces a fixed end, hence a degree below four, and NOT the printed
equality `deg = 3`. -/
theorem srv_downComponentDichotomy_of_affected (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    {state : Finset M.Atom} (haff : srvDownComponentAffected M C state) :
    srvDownComponentDichotomy M C state := by
  intro e hpar h
  rcases haff e hpar h with ⟨x, hx, y, hadj, hy⟩ | h2
  · exact Or.inl (M.r106_exists_degreeIn_le_three_of_bondAdjacent hpath htop
      hbottom hx hadj hy)
  · exact Or.inr h2

/-- **The printed "which creates a fixed end in `M_D` (or a fixed end in each
newly created component of `W` in the presence of O-atoms)"**, page 148, in
the form that settles the component: a single fixed end anywhere in the
component of the `M~_zD` endpoint of `e` already keeps that component out of
`M_U`, because a full component is one all of whose atoms have degree four and
degree four leaves no port for a fixed end. -/
theorem srv_downComponentStays_of_fixedPort (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} {state : Finset M.Atom} {e : M.BondEdge}
    {h : C.hbond.childAtom e ∈ C.downPart state}
    (hfix : ∃ b ∈ M.componentOfAtomIn (C.downPart state)
      ⟨C.hbond.childAtom e, h⟩, (M.fixedPortsIn state b).Nonempty) :
    C.hbond.childAtom e ∉ C.addedPart state := by
  classical
  intro hmem
  obtain ⟨_, hfull, _⟩ :=
    (M.opt1_mem_udFullOneBondPart C.hbond (C.downPart state) C.upTarget state
      (C.hbond.childAtom e)).mp hmem
  obtain ⟨b, hb, q, hq⟩ := hfix
  have h4 := hfull b hb
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom state b
  have hpos : 0 < (M.fixedPortsIn state b).card := Finset.card_pos.mpr ⟨q, hq⟩
  omega

/-- **Both printed survival sentences of page 149, for one execution of
Option 1.**  What is left of them after this is the deg-2 clause
`srvSegmentNoDegTwo` and the printed case split in its affected form
`srvDownComponentAffected`, each carried as a hypothesis; everything else is
read off the execution.  Gap 2(d) of the header says why the case split is
carried in that form and not as `srvDownComponentDichotomy`. -/
theorem srv_survives_and_stays (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hdeg : srvSegmentNoDegTwo M C) {fin : Opt1State M}
    (hreach : M.Opt1Reaches C (opt1Start C) fin)
    (haffY : srvDownComponentAffected M C fin.remaining) :
    tc15SegmentSurvives M C.hbond C.refinement C.zetaD C.Ycomp
        fin.remaining ∧
      tc15DownComponentStays M C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
        fin.remaining :=
  ⟨srv_segmentSurvives_of_reaches hgeom hdeg hreach,
    srv_downComponentStays_of_dichotomy M
      (srv_downComponentDichotomy_of_affected M hpath htop hbottom haffY)⟩

/-! ## The bond from `M~_zU` down into `M~_zD` under Option 1 -/

/-- An atom of `M~_zD` is not in the zone `Y u M~_zU` of Proposition
12.15(3a): `Y` avoids both thin layers and the two thin layers are
disjoint. -/
theorem usv_thin_zetaD_not_mem_upZone {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {a : M.Atom}
    (ha : a ∈ C.refinement.atomsAtThin C.zetaD) : a ∉ C.upZone := by
  rw [Opt1Setup.upZone, Finset.mem_union]
  rintro (hY | hU)
  · exact (opt1_ycomp_not_mem_thin C hgeom hY).2 ha
  · exact opt1_thin_disjoint C hgeom ha hU

/-- An atom of `M~_zU` is not in the zone `Y u V` of Proposition 12.15(3a):
`Y` avoids both thin layers and `V` is part of `M~_zD`. -/
theorem usv_thin_zetaU_not_mem_downZone {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {a : M.Atom}
    (ha : a ∈ C.refinement.atomsAtThin C.zetaU) : a ∉ C.downZone := by
  rw [Opt1Setup.downZone, Finset.mem_union]
  rintro (hY | hV)
  · exact (opt1_ycomp_not_mem_thin C hgeom hY).1 ha
  · exact opt1_thin_disjoint C hgeom
      (M.ud_definition1214LayerV_subset C.hbond C.refinement C.zetaD C.zetaU
        C.Ycomp hV) ha

/-- **The printed "the component `X` has at least one bond connecting to
`M~_zU u Y`"**, page 149, for a bond from `M~_zU`: that bond puts its `M~_zD`
endpoint into the set `V` of Definition 12.14, which is the printed reason
the component of that endpoint "is thus not cut as free in Option 1
(iii)". -/
theorem usv_childAtom_mem_bandV {C : M.Opt1Setup} {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    C.hbond.childAtom e ∈ C.bandV := by
  classical
  rw [Opt1Setup.bandV, definition1214LayerV, M.ud_mem_definition1214V]
  refine ⟨hchild, e, ?_⟩
  rw [M.ud_mem_udBondsBetween]
  exact Or.inr ⟨Finset.mem_union_left _ hpar,
    M.mem_componentOfAtomIn_self _ ⟨C.hbond.childAtom e, hchild⟩⟩

/-- **The maximal ov-segment of a bond from `M~_zU` down into `M~_zD` does not
grow.**

A serial passage of Definition 3.1(4) out of such a bond happens at an O-atom
carrying the bond on one side, and the edge-arity clause of
`LinePathWellFormed` makes that atom an endpoint of the bond.  A passage at
the `M~_zU` endpoint sends the whole maximal ov-segment through the
`topSegment` clause of `Opt1Geometry` into `Y u M~_zU`, which the `M~_zD`
endpoint is not in; a passage at the `M~_zD` endpoint sends it through the
`bottomSegment` clause into `Y u V`, which the `M~_zU` endpoint is not in.
So no passage happens at all, and every edge of the segment is the bond. -/
theorem usv_eq_of_sameSegment {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    {f : M.Edge} (hsame : M.SameMaximalOvSegment e.1 f) : f = e.1 := by
  induction hsame with
  | refl => rfl
  | @tail b c _ hbc ih =>
      exfalso
      rw [ih] at hbc
      have hcsame : M.SameMaximalOvSegment e.1 c :=
        M.sameMaximalOvSegment_of_oSerialAdjacent hbc
      rcases hbc with ⟨o, -, hser⟩ | ⟨o, -, hser⟩
      · have ho : o = C.hbond.parentAtom e :=
          hpath.eq_atom_of_edgeAtAtomOnSide hser.1
            (C.hbond.parentVia_endpoints e).2.1
        obtain ⟨q, hqa, hqs, hqe⟩ :=
          (M.edgeAtAtomOnSide_iff _ _ _).mp hser.2.1
        have hzone : M.portAtom q ∈ C.upZone := by
          rw [hqa, ho, Opt1Setup.upZone]
          exact Finset.mem_union_right _ hpar
        have hsub : M.segmentAtoms (M.portEdge q) ⊆ C.upZone :=
          hgeom.topSegment q hzone hqs
        rw [hqe, ← M.segmentAtoms_congr hcsame] at hsub
        exact usv_thin_zetaD_not_mem_upZone hgeom hchild
          (hsub (tc15_childAtom_mem_segmentAtoms C.hbond e))
      · have ho : o = C.hbond.childAtom e :=
          hpath.eq_atom_of_edgeAtAtomOnSide hser.2.1
            (C.hbond.parentVia_endpoints e).2.2
        obtain ⟨q, hqa, hqs, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hser.1
        have hzone : M.portAtom q ∈ C.downZone := by
          rw [hqa, ho, Opt1Setup.downZone]
          exact Finset.mem_union_right _ (usv_childAtom_mem_bandV hpar hchild)
        have hsub : M.segmentAtoms (M.portEdge q) ⊆ C.downZone :=
          hgeom.bottomSegment q hzone hqs
        rw [hqe, ← M.segmentAtoms_congr hcsame] at hsub
        exact usv_thin_zetaU_not_mem_downZone hgeom hpar
          (hsub (tc15_parentAtom_mem_segmentAtoms C.hbond e))

/-- A port carrying a bond on a given side is the unique such port of the
bond, since a bond has exactly one port on each side. -/
theorem usv_eq_portOnSide (hbond : M.BondOrientationWellFormed)
    (bond : M.BondEdge) {p : M.Port} {side : Side}
    (hedge : M.portEdge p = bond.1) (hside : M.portSide p = side) :
    p = hbond.portOnSide bond side := by
  classical
  have hcard : (M.portsOfEdgeOnSide bond.1 side).card = 1 := by
    cases side with
    | bottom => exact hbond.bottomPort_card bond.1 bond.2
    | top => exact hbond.topPort_card bond.1 bond.2
  refine Finset.card_le_one.mp (le_of_eq hcard) p ?_ _
    (hbond.portOnSide_mem bond side)
  exact (M.mem_portsOfEdgeOnSide bond.1 side p).mpr ⟨hedge, hside⟩

/-- **The maximal ov-segment of this bond is the bond itself.**  A bond
running from `M~_zU` down into `M~_zD` carries no atom on its maximal
ov-segment beyond its own two endpoints.

This is `usv_eq_of_sameSegment` read at every port of the segment: a serial
passage at either endpoint would hand the whole segment to one of the two
ov-segment clauses of `Opt1Geometry` and confine it to a set that the other
endpoint misses.

It is NOT the printed parenthetical of Definition 8.3(1), printed page 68:

> "If `M` contains only C-atoms (so each maximal ov-segment is just a bond),
> then we simply break each bond `e` between an atom in `A` and an atom in
> `M\A`"

There the conclusion is drawn for EVERY maximal ov-segment of a molecule, as
a consequence of that molecule having no O-atoms at all; it is a remark about
the molecule, not about one bond.  Here nothing is assumed about the O-atoms
of `M`, and the conclusion is reached for this one bond out of the geometry
of Option 1.  That both of its endpoints are C-atoms is a separate
consequence of the same geometry - `usv_parentAtom_kind_c` and
`usv_childAtom_kind_c` - proved from `usv_eq_of_sameSegment` directly and not
from this lemma. -/
theorem usv_segmentAtoms_subset_pair {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.segmentAtoms e.1 ⊆ {C.hbond.parentAtom e, C.hbond.childAtom e} := by
  classical
  intro a ha
  obtain ⟨p, hp, hsame⟩ := (M.mem_segmentAtoms e.1 a).mp ha
  have hedge : M.portEdge p = e.1 :=
    usv_eq_of_sameSegment hpath hgeom hpar hchild hsame
  cases hside : M.portSide p with
  | bottom =>
      have hport : p = C.hbond.portOnSide e .bottom :=
        usv_eq_portOnSide C.hbond e hedge hside
      refine Finset.mem_insert.mpr (Or.inl ?_)
      rw [← hp, hport]
      rfl
  | top =>
      have hport : p = C.hbond.portOnSide e .top :=
        usv_eq_portOnSide C.hbond e hedge hside
      refine Finset.mem_insert.mpr (Or.inr ?_)
      rw [Finset.mem_singleton, ← hp, hport]
      rfl

/-- The `M~_zU` endpoint of a bond running down into `M~_zD` is a C-atom: at
an O-atom the serial partner above the bond exists, and the `topSegment`
clause of `Opt1Geometry` would then confine the whole maximal ov-segment to
`Y u M~_zU`, which the `M~_zD` endpoint is not in. -/
theorem usv_parentAtom_kind_c {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.atomKind (C.hbond.parentAtom e) = .C := by
  cases hkind : M.atomKind (C.hbond.parentAtom e) with
  | C => rfl
  | O =>
      exfalso
      obtain ⟨upper, hserial⟩ := M.exists_serialAt_upper hpath
        (C.hbond.parentVia_endpoints e).2.1
      have hsame : M.SameMaximalOvSegment e.1 upper :=
        M.sameMaximalOvSegment_of_oSerialNext ⟨_, hkind, hserial⟩
      obtain ⟨q, hqa, hqs, hqe⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp hserial.2.1
      have hzone : M.portAtom q ∈ C.upZone := by
        rw [hqa, Opt1Setup.upZone]
        exact Finset.mem_union_right _ hpar
      have hsub : M.segmentAtoms (M.portEdge q) ⊆ C.upZone :=
        hgeom.topSegment q hzone hqs
      rw [hqe, ← M.segmentAtoms_congr hsame] at hsub
      exact usv_thin_zetaD_not_mem_upZone hgeom hchild
        (hsub (tc15_childAtom_mem_segmentAtoms C.hbond e))

/-- The `M~_zD` endpoint of a bond running down from `M~_zU` is a C-atom: at
an O-atom the serial partner below the bond exists, and the `bottomSegment`
clause of `Opt1Geometry` would then confine the whole maximal ov-segment to
`Y u V`, which the `M~_zU` endpoint is not in. -/
theorem usv_childAtom_kind_c {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.atomKind (C.hbond.childAtom e) = .C := by
  cases hkind : M.atomKind (C.hbond.childAtom e) with
  | C => rfl
  | O =>
      exfalso
      obtain ⟨lower, hserial⟩ := M.exists_serialAt_lower hpath
        (C.hbond.parentVia_endpoints e).2.2
      have hsame : M.SameMaximalOvSegment e.1 lower :=
        M.sameMaximalOvSegment_symm
          (M.sameMaximalOvSegment_of_oSerialNext ⟨_, hkind, hserial⟩)
      obtain ⟨q, hqa, hqs, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hserial.1
      have hzone : M.portAtom q ∈ C.downZone := by
        rw [hqa, Opt1Setup.downZone]
        exact Finset.mem_union_right _ (usv_childAtom_mem_bandV hpar hchild)
      have hsub : M.segmentAtoms (M.portEdge q) ⊆ C.downZone :=
        hgeom.bottomSegment q hzone hqs
      rw [hqe, ← M.segmentAtoms_congr hsame] at hsub
      exact usv_thin_zetaU_not_mem_downZone hgeom hpar
        (hsub (tc15_parentAtom_mem_segmentAtoms C.hbond e))

/-- A C-atom with no top fixed end that carries one non-fixed bottom port
has at most one fixed end, hence degree at least three: the printed "two
bottom fixed ends" case of the deg-2 clause of page 149 is excluded at it.
This is the mirror of `srv_three_le_degreeIn_of_topPort`. -/
theorem usv_three_le_degreeIn_of_bottomPort (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S X : Finset M.Atom} (hmono : M.NoCTopFixedEndIn S X) {a : M.Atom}
    (haX : a ∈ X) (hC : M.atomKind a = .C) (p : M.Port)
    (hatom : M.portAtom p = a) (hside : M.portSide p = .bottom)
    (hnf : M.portForm S p ≠ .nonemptyEnd .fixed) : 3 ≤ M.degreeIn S a := by
  classical
  have hpmem : p ∈ M.bottomPortsAt a :=
    (M.mem_bottomPortsAt a p).mpr ⟨hatom, hside⟩
  have hsub : M.fixedPortsIn S a ⊆ (M.bottomPortsAt a).erase p := by
    intro q hq
    rw [M.mem_fixedPortsIn] at hq
    obtain ⟨hqa, hqf⟩ := hq
    have hqbot : M.portSide q = .bottom := by
      cases hq2 : M.portSide q with
      | bottom => rfl
      | top =>
          refine absurd hqf (hmono q ?_ ?_ hq2)
          · rw [hqa]; exact haX
          · rw [hqa]; exact hC
    refine Finset.mem_erase.mpr
      ⟨?_, (M.mem_bottomPortsAt a q).mpr ⟨hqa, hqbot⟩⟩
    intro hEq
    exact hnf (hEq ▸ hqf)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hpmem, M.card_bottomPortsAt hbottom a] at hcard
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  omega

/-- **The printed "`e` remains a UD connection after Option 1", read at its
`M~_zU` endpoint**, page 149.

While the maximal ov-segment of `e` is intact the `M~_zU` endpoint of `e`
carries the bond `e` on a bottom port, so if it is a C-atom of a zone with no
C-top fixed end then it has degree at least three and neither deg-2 loop of
Option 1 can cut it. -/
theorem usv_three_le_degreeIn_parentAtom (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} {S X : Finset M.Atom}
    (hmono : M.NoCTopFixedEndIn S X) {e : M.BondEdge}
    (haX : C.hbond.parentAtom e ∈ X)
    (hC : M.atomKind (C.hbond.parentAtom e) = .C)
    (hintact : M.SegmentIntact S e.1) :
    3 ≤ M.degreeIn S (C.hbond.parentAtom e) := by
  have hsegp : M.SegmentIntact S
      (M.portEdge (C.hbond.portOnSide e Side.bottom)) := by
    rw [C.hbond.portEdge_portOnSide e Side.bottom]
    exact hintact
  refine usv_three_le_degreeIn_of_bottomPort M htop hbottom hmono haX hC
    (C.hbond.portOnSide e Side.bottom) rfl
    (C.hbond.portSide_portOnSide e Side.bottom) ?_
  rw [M.portForm_of_intact hsegp, C.hbond.portEdge_portOnSide e Side.bottom,
    e.2]
  exact fun h => EdgeForm.noConfusion h

/-- **The printed deg-2 clause of page 149, with nothing left over**, for a
bond running from `M~_zU` down into `M~_zD`.

The maximal ov-segment of such a bond is the bond itself, and both of its
endpoints are C-atoms of a zone carrying one of the two fixed-end clauses of
Proposition 12.15(3a): the `M~_zU` endpoint carries the bond on a bottom port
inside `Y u M~_zU`, the `M~_zD` endpoint on a top port inside `Y u V`.  Both
therefore have degree at least three in every configuration Option 1 passes
through, so neither deg-2 loop can reach the segment. -/
theorem usv_degreeIn_ne_two (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hpath : M.LinePathWellFormed) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hmono : M.Opt1MonoInvariant C st) {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    (hintact : M.SegmentIntact st.remaining e.1) {a : M.Atom}
    (ha : a ∈ M.segmentAtoms e.1) : M.degreeIn st.remaining a ≠ 2 := by
  classical
  rcases Finset.mem_insert.mp
    (usv_segmentAtoms_subset_pair hpath hgeom hpar hchild ha) with hEq | hEq
  · subst hEq
    have hzone : M.portAtom (C.hbond.portOnSide e Side.bottom) ∈
        st.remaining ∩ C.upZone := by
      refine Finset.mem_inter.mpr
        ⟨hintact (tc15_parentAtom_mem_segmentAtoms C.hbond e), ?_⟩
      rw [Opt1Setup.upZone]
      exact Finset.mem_union_right _ hpar
    have h3 := usv_three_le_degreeIn_parentAtom M htop hbottom (C := C)
      hmono.noTop hzone (usv_parentAtom_kind_c hpath hgeom hpar hchild)
      hintact
    omega
  · rw [Finset.mem_singleton] at hEq
    subst hEq
    have hzone : M.portAtom (C.hbond.portOnSide e Side.top) ∈
        st.remaining ∩ C.downZone := by
      refine Finset.mem_inter.mpr
        ⟨hintact (tc15_childAtom_mem_segmentAtoms C.hbond e), ?_⟩
      rw [Opt1Setup.downZone]
      exact Finset.mem_union_right _ (usv_childAtom_mem_bandV hpar hchild)
    have h3 := srv_three_le_degreeIn_childAtom M htop hbottom (C := C)
      hmono.noBottom hzone (usv_childAtom_kind_c hpath hgeom hpar hchild)
      hintact
    omega

/-- **The printed "we only cut components not contained in `Y`"**, page 149,
for a bond from `M~_zU`: neither endpoint of such a bond lies in one of the
four named sets of Option 1, the `M~_zU` endpoint because it lies in
`Y u M~_zU` and the `M~_zD` endpoint because it lies in `Y u V`. -/
theorem usv_segmentAtoms_not_mem_cuts {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    {a : M.Atom} (ha : a ∈ M.segmentAtoms e.1) :
    a ∉ C.above ∧ a ∉ C.below ∧ a ∉ C.outside ∧ a ∉ C.isolated := by
  classical
  rcases Finset.mem_insert.mp
    (usv_segmentAtoms_subset_pair hpath hgeom hpar hchild ha) with hEq | hEq
  · subst hEq
    refine opt1_upZone_not_mem_cuts C hgeom ?_
    rw [Opt1Setup.upZone]
    exact Finset.mem_union_right _ hpar
  · rw [Finset.mem_singleton] at hEq
    subst hEq
    refine opt1_downZone_not_mem_cuts C hgeom ?_
    rw [Opt1Setup.downZone]
    exact Finset.mem_union_right _ (usv_childAtom_mem_bandV hpar hchild)

/-- The maximal ov-segment of a bond from `M~_zU` down into `M~_zD` is intact
when Option 1 starts: both of its atoms lie in a thin layer and so survive
the refining of Definition 12.8. -/
theorem usv_segmentIntact_start {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.SegmentIntact (opt1Start C).remaining e.1 := by
  classical
  have hsurv : M.segmentAtoms e.1 ⊆ C.refinement.survivors := by
    intro a ha
    rcases Finset.mem_insert.mp
      (usv_segmentAtoms_subset_pair hpath hgeom hpar hchild ha) with hEq | hEq
    · subst hEq
      rw [C.refinement.mem_survivors]
      exact ((C.refinement.mem_atomsAtThin _ _).mp hpar).1
    · rw [Finset.mem_singleton] at hEq
      subst hEq
      rw [C.refinement.mem_survivors]
      exact ((C.refinement.mem_atomsAtThin _ _).mp hchild).1
  exact hsurv

/-- **The printed "each cutting in Option 1 (ii) cannot break the maximal
ov-segment containing `e`"**, page 149, for ONE legal step and a bond running
from `M~_zU` down into `M~_zD`. -/
theorem usv_segmentIntact_step (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hpath : M.LinePathWellFormed) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hmono : M.Opt1MonoInvariant C st) {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    {A : Finset M.Atom} {st' : Opt1State M} (hstep : M.Opt1Step C st A st')
    (hintact : M.SegmentIntact st.remaining e.1) :
    M.SegmentIntact st'.remaining e.1 := by
  classical
  intro a ha
  obtain ⟨hab, hbe, hou, his⟩ :=
    usv_segmentAtoms_not_mem_cuts hpath hgeom hpar hchild ha
  rw [srv_remaining_eq_sdiff hstep, Finset.mem_sdiff]
  refine ⟨hintact ha, fun hA => ?_⟩
  rcases srv_cut_mem hstep hA with h | h | h | h | h
  · exact hab h
  · exact hbe h
  · exact hou h
  · exact his h
  · exact usv_degreeIn_ne_two M htop hbottom hpath hgeom hmono hpar hchild
      hintact ha h

/-- **The first printed survival sentence of page 149 for the bonds running
from `M~_zU` down into `M~_zD`, with no remainder.**

Along a whole execution of Option 1 the maximal ov-segment of such a bond
stays inside the surviving molecule.  Unlike the `Y` bonds of the `srv`
section, this needs no extra deg-2 hypothesis: the segment is the bond itself
and both of its endpoints have degree at least three throughout. -/
theorem usv_segmentIntact_of_reaches (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    {fin : Opt1State M} (hreach : M.Opt1Reaches C (opt1Start C) fin) :
    M.SegmentIntact fin.remaining e.1 := by
  induction hreach with
  | refl => exact usv_segmentIntact_start hpath hgeom hpar hchild
  | @tail b c hab hbc ih =>
      obtain ⟨A, hA⟩ := hbc
      exact usv_segmentIntact_step M htop hbottom hpath hgeom
        (opt1_monoInvariant_of_reaches M hpath hacyclic hreg htop hbottom
          hgeom hab hinit) hpar hchild hA ih

/-- **The printed case split of page 149**, carried as a hypothesis for the
bonds running from `M~_zU` down into `M~_zD`:

> "Moreover, if the component `X` is not affected by the cuttings in Option 1
> (i.e. no atom in `X` is cut, and no fixed end is created at atoms in `X`),
> then we must have `Z1 subset Y` so `e'` is also a UD connection that is
> still connected to `e` via `M_D` even after Option 1; if `X` is affected,
> then the (possibly new) component of `X` containing `n` will contain at
> least one deg 3 atom after Option 1 (cf. Remark 10.6)."

This is `srvDownComponentDichotomy` with the `Y` endpoint replaced by an
`M~_zU` endpoint, and it is carried for the same reason: both branches are
about the EXIT bond `e'`, which gap 3 of the header explains is not tracked
here, so the case split itself is not available.  Its second branch is no
longer assumed: Remark 10.6 is proved in `Remark106.lean` and
`usv_upCrossingDichotomy_of_affected` below derives that branch from it, at
the strength Remark 10.6 actually gives, namely degree at most three. -/
def usvUpCrossingDichotomy (M : RawIncidence) (C : M.Opt1Setup)
    (state : Finset M.Atom) : Prop :=
  ∀ e : M.BondEdge,
    C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU →
    ∀ h : C.hbond.childAtom e ∈ C.downPart state,
      (∃ b ∈ M.componentOfAtomIn (C.downPart state)
          ⟨C.hbond.childAtom e, h⟩, M.degreeIn state b ≤ 3) ∨
        2 ≤ (M.udIntactBondsBetween C.hbond state
          (M.componentOfAtomIn (C.downPart state)
            ⟨C.hbond.childAtom e, h⟩) C.upTarget).card

/-- **The second printed survival sentence of page 149** for a bond running
from `M~_zU` down into `M~_zD`: under the printed case split its `M~_zD`
endpoint is not swept into `M_U` with a full one-bond component, because the
affected branch gives an atom of degree three, which is not four, and the
unaffected branch gives two surviving bonds to `M~_zU u Y`, which is not
one. -/
theorem usv_upCrossingStays_of_dichotomy (M : RawIncidence)
    {C : M.Opt1Setup} {state : Finset M.Atom}
    (hdich : usvUpCrossingDichotomy M C state) (e : M.BondEdge)
    (hpar : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU) :
    C.hbond.childAtom e ∉ M.udFullOneBondPart C.hbond
      (state ∩ C.refinement.atomsAtThin C.zetaD)
      (C.refinement.atomsAtThin C.zetaU ∪ C.Ycomp) state := by
  classical
  intro hmem
  obtain ⟨hD, hfull, hcard⟩ :=
    (M.opt1_mem_udFullOneBondPart C.hbond (C.downPart state) C.upTarget state
      (C.hbond.childAtom e)).mp hmem
  rcases hdich e hpar hD with ⟨b, hb, hb3⟩ | h2
  · have h4 := hfull b hb
    omega
  · omega

/-- **The printed case split with its second branch discharged**, for the
bonds running from `M~_zU` down into `M~_zD`.  This is
`srvDownComponentAffected` with the `Y` endpoint replaced by an `M~_zU`
endpoint. -/
def usvUpCrossingAffected (M : RawIncidence) (C : M.Opt1Setup)
    (state : Finset M.Atom) : Prop :=
  ∀ e : M.BondEdge,
    C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU →
    ∀ h : C.hbond.childAtom e ∈ C.downPart state,
      (∃ x ∈ M.componentOfAtomIn (C.downPart state)
          ⟨C.hbond.childAtom e, h⟩,
            ∃ y : M.Atom, M.BondAdjacent x y ∧ y ∉ state) ∨
        2 ≤ (M.udIntactBondsBetween C.hbond state
          (M.componentOfAtomIn (C.downPart state)
            ⟨C.hbond.childAtom e, h⟩) C.upTarget).card

/-- **Remark 10.6 discharges the affected branch**, for the `M~_zU` bonds. -/
theorem usv_upCrossingDichotomy_of_affected (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    {state : Finset M.Atom} (haff : usvUpCrossingAffected M C state) :
    usvUpCrossingDichotomy M C state := by
  intro e hpar h
  rcases haff e hpar h with ⟨x, hx, y, hadj, hy⟩ | h2
  · exact Or.inl (M.r106_exists_degreeIn_le_three_of_bondAdjacent hpath htop
      hbottom hx hadj hy)
  · exact Or.inr h2

/-- **`vacUpCrossingSurvives` for a real execution of Option 1.**

The first printed survival sentence is proved outright from the execution;
the second comes from the printed case split, carried as the hypothesis
`usvUpCrossingAffected` - the printed "if the component `X` is not affected
by the cuttings in Option 1 ... if `X` is affected" of page 149, in the
printed MEANING of "affected" (some atom of the component carries a bond to
an atom the state no longer holds), with the degree branch derived from
Remark 10.6 by `usv_upCrossingDichotomy_of_affected`.

It is NOT stated over `usvUpCrossingDichotomy`, and gap 2(d) of the header
says why: at an execution that predicate is EQUIVALENT to this conclusion,
so a version of this theorem over it assumes what it proves.  What the
affected predicate is instead is STRONGER than the conclusion: it implies it
(that is the route taken here) and is not implied by it, since an atom can
have degree at most three in the surviving state because of a fixed end the
molecule already carried, with nothing cut anywhere near it.  Gap 2(d) names
the compiled probes for both halves of that statement. -/
theorem usv_upCrossingSurvives_of_reaches (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) {fin : Opt1State M}
    (hreach : M.Opt1Reaches C (opt1Start C) fin)
    (haffU : usvUpCrossingAffected M C fin.remaining) :
    vacUpCrossingSurvives M C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
      fin.remaining := by
  intro e hpar hchild
  exact ⟨usv_segmentIntact_of_reaches M hpath hacyclic hreg htop hbottom
      hgeom hinit hpar hchild hreach,
    usv_upCrossingStays_of_dichotomy M
      (usv_upCrossingDichotomy_of_affected M hpath htop hbottom haffU)
      e hpar⟩

/-- **The printed first case of page 149 with its two printed survival
sentences, for a state that an execution of Option 1 reaches.**

The printed first case is only "either does not intersect `M~_(zD:zU)`",
printed page 149; it names NO bond.  The bond of `p` running from `M~_zD` up
into `M~_zU` - `vacLineCrossesToUp` - is what that case is read as here, and
gap 1(b) of the header concedes that its existence is not derived in this
file: the print reads it off `p in S3 subset S2 subset S` and the particle
line structure of `p`, neither of which is formalized here.

Of that bond the print argues two things.  The first is "each cutting in
Option 1 (ii) cannot break the maximal ov-segment containing `e`", printed
page 149.  The second is that `e` "remains a UD connection after Option 1",
which page 149 justifies by "Since the component `X` has at least one bond
connecting to `M~_zU u Y` and is thus not cut as free in Option 1 (iii)".
The wording "this component within `W` must stay in `M_D` instead of being
included in `M_U` (see Figure 53)" is NOT on page 149: it occurs exactly
once in the source, on printed page 148, inside the proof of (3b) - "the
number of components of `M_D` is at least `G`" - and there it is a
CONSEQUENCE of the goodness claim of that proof ("This claim then implies
that ..."), not a step of (3c).  The direction of implication in this file
is the opposite one: the component staying out of `M_U` is what is assumed
here (through the case split), and goodness is taken separately, from
`halt`.

This lemma supplies both sentences for any state that an execution of Option
1 reaches from `opt1Start`: the first from `usv_segmentIntact_of_reaches`,
which needs nothing but the execution, and the second from
`usv_upCrossingStays_of_dichotomy`, fed by the printed case split in its
affected form `usvUpCrossingAffected` - gap 2(c) of the header says why the
case split stays a hypothesis, and gap 2(d) says why it is the affected form
and not `usvUpCrossingDichotomy` that is carried.

`M.Opt1Reaches` is `Relation.ReflTransGen`, so `hreach` is satisfied by the
zero-step run as well, in which nothing has been cut; this theorem is not
about a terminating execution, and does not ask for `fin.stage = .finished`.

This is what `vac_udConnectionBound_of_opt1Reaches` feeds to
`vac_udConnectionBound_of_lineCrossing`. -/
theorem usv_lineCrossesToUpStays_of_reaches (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) {fin : Opt1State M}
    (hreach : M.Opt1Reaches C (opt1Start C) fin)
    (haffU : usvUpCrossingAffected M C fin.remaining) {p : M.Line}
    (hcross : vacLineCrossesToUp M C.hbond C.refinement C.zetaD C.zetaU p) :
    usvLineCrossesToUpStays M C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
      fin.remaining p := by
  obtain ⟨e, hline, hchild, hpar⟩ := hcross
  exact ⟨e, hline, hchild, hpar,
    usv_segmentIntact_of_reaches M hpath hacyclic hreg htop hbottom hgeom
      hinit hpar hchild hreach,
    usv_upCrossingStays_of_dichotomy M
      (usv_upCrossingDichotomy_of_affected M hpath htop hbottom haffU)
      e hpar⟩

/-! ## What the survival hypotheses of this file amount to -/

/-- **The first disclosure of gap 2: the survival hypothesis IS the
conclusion.**

Under the four hypotheses that `tc15_udConnectionBound_of_entryExitPath`
carries beside it - `hup`, `hdown`, `hYsub` and `zD < zU` - the predicate
`vacAttachedSurvives` is equivalent to "every bond attached to `p` running
from `M~_zU u Y` down into `M~_zD` is a UD connection of `U`", while the
conclusion of `tc15_exists_connection_of_entryExitPath` is that SOME such
bond is.  The printed sentence "we know that `e` remains a UD connection
after Option 1" of page 149 is therefore not a side condition of the
formalization: it is the thing to be proved, assumed universally.

This theorem is used nowhere.  It is here so that the reader does not have to
work the equivalence out. -/
theorem usv_attachedSurvives_iff_isConnection
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {Rf : data.Refinement} {zetaD zetaU : ThinLayer data.bounds}
    {Y state : Finset M.Atom} {U : M.UDMolecule hbond}
    (hup : U.up = M.udUpSet hbond Rf zetaD zetaU Y state)
    (hdown : U.down = M.udDownSet hbond Rf zetaD zetaU Y state)
    (hYsub : Y ⊆ Rf.atomsThinIoo zetaD zetaU) (hlt : zetaD.Lt zetaU)
    (p : M.Line) :
    vacAttachedSurvives M hbond Rf zetaD zetaU Y state p ↔
      ∀ e : M.BondEdge, tc15AttachedTo M hbond Y e p →
        hbond.parentAtom e ∈ Rf.atomsAtThin zetaU ∪ Y →
          hbond.childAtom e ∈ Rf.atomsAtThin zetaD → U.IsConnection e := by
  have hcarrier : U.carrier = state := by
    rw [UDMolecule.carrier, hup, hdown,
      M.ud_udUpSet_union_udDownSet hbond Rf zetaD zetaU Y state]
  constructor
  · intro h e hatt hmU hchild
    obtain ⟨hintact, hstay⟩ := h e hatt hmU hchild
    exact vac_isConnection_of_upEnd hup hdown hYsub hlt hchild hmU hintact
      hstay
  · intro h e hatt hmU hchild
    obtain ⟨hseg, -⟩ := h e hatt hmU hchild
    rw [hcarrier] at hseg
    refine ⟨hseg, ?_⟩
    have hdn : hbond.childAtom e ∈ U.down :=
      (UDMolecule.ud_isConnection_orientation (h e hatt hmU hchild)).2
    rw [hdown, udDownSet, Finset.mem_sdiff] at hdn
    intro hmem
    exact hdn.2 (by rw [udUpSet]; exact Finset.mem_union_right _ hmem)

/-- **The second disclosure of gap 2: the two "stays" halves empty the second
clause of the printed `M_U`.**

`tc15DownComponentStays` and `vacUpCrossingSurvives`, quantified over all
bonds of their shapes as `vac_attachedSurvives_of_parts` and the `srv` and
`usv` sections use them, together force

> "all the components in `M~_{zD}` that are full (after Option 1) and have
> exactly one bond connecting to `M~_{zU} u Y`"

of the printed definition of `M_U`, page 147, to be empty, so that `M_U` is
`M_UD n (M~_zU u Y)` on the nose.  The mechanism is that the one bond of such
a component has its `M~_zU u Y` endpoint on the parent side, by `hparent`
together with `zD < zU` and `hYsub`, so one of the two hypotheses applies to
it and excludes its `M~_zD` endpoint, and the set is closed under the
components of `M~_zD`.

The print does not state that restriction, nothing printed implies it, and
page 148 argues "it must either have 2 bonds connecting to `M_U`, or contain
a deg 3 atom (otherwise it would have been included in `M_U` by the
definition of `M_U`)", which presupposes that such components can occur.

This theorem is used nowhere.  It is here so that the restriction that the
discharge route of this file imposes is on the record. -/
theorem usv_fullOneBondPart_empty_of_parts
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {Rf : data.Refinement} {zetaD zetaU : ThinLayer data.bounds}
    {Y state : Finset M.Atom}
    (hparent : ∀ d u : M.Atom, M.Parent d u →
      (Rf.thinLayer u).Le (Rf.thinLayer d))
    (hlt : zetaD.Lt zetaU) (hYsub : Y ⊆ Rf.atomsThinIoo zetaD zetaU)
    (hstay : tc15DownComponentStays M hbond Rf zetaD zetaU Y state)
    (hsurv : vacUpCrossingSurvives M hbond Rf zetaD zetaU Y state) :
    M.udFullOneBondPart hbond (state ∩ Rf.atomsAtThin zetaD)
      (Rf.atomsAtThin zetaU ∪ Y) state = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a hmem
  obtain ⟨ha, -, hcard⟩ :=
    (M.opt1_mem_udFullOneBondPart hbond (state ∩ Rf.atomsAtThin zetaD)
      (Rf.atomsAtThin zetaU ∪ Y) state a).mp hmem
  obtain ⟨f, hfeq⟩ := Finset.card_eq_one.mp hcard
  have hf : f ∈ M.udIntactBondsBetween hbond state
      (M.componentOfAtomIn (state ∩ Rf.atomsAtThin zetaD) ⟨a, ha⟩)
      (Rf.atomsAtThin zetaU ∪ Y) := by
    rw [hfeq]
    exact Finset.mem_singleton_self f
  rw [M.ud_mem_udIntactBondsBetween] at hf
  have hcompD : M.componentOfAtomIn (state ∩ Rf.atomsAtThin zetaD) ⟨a, ha⟩ ⊆
      state ∩ Rf.atomsAtThin zetaD := fun x hx =>
    ((M.mem_componentOfAtomIn _ ⟨a, ha⟩ x).mp hx).1
  rcases hf.1 with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · have hpD := Finset.mem_inter.mp (hcompD hp)
    have hle := hparent _ _ ⟨f.1, hbond.parentVia_endpoints f⟩
    rw [((Rf.mem_atomsAtThin _ _).mp hpD.2).2] at hle
    rcases Finset.mem_union.mp hc with hcU | hcY
    · rw [((Rf.mem_atomsAtThin _ _).mp hcU).2] at hle
      exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le hlt hle)
    · have hIoo := (Rf.mem_atomsThinIoo _ _ _).mp (hYsub hcY)
      exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le hIoo.2.1 hle)
  · have hcD := Finset.mem_inter.mp (hcompD hc)
    have hnot : hbond.childAtom f ∉ M.udFullOneBondPart hbond
        (state ∩ Rf.atomsAtThin zetaD) (Rf.atomsAtThin zetaU ∪ Y) state := by
      rcases Finset.mem_union.mp hp with hpU | hpY
      · exact (hsurv f hpU hcD.2).2
      · exact hstay f hpY hcD.2
    exact hnot (M.opt1_mem_fullOneBondPart_of_sameComponent hbond ha
      (hcompD hc) hmem ((M.mem_componentOfAtomIn _ ⟨a, ha⟩ _).mp hc).2)

/-! ## The deg-2 clause for the `Y` bonds, with no residual -/

/-- An edge that hangs below one atom and above another is a bond: an end
carries at most one port, by the edge-arity clauses of
`LinePathWellFormed`. -/
theorem ord_edgeForm_eq_bond_of_sides (hpath : M.LinePathWellFormed)
    {f : M.Edge} {low high : M.Atom}
    (hlow : M.EdgeAtAtomOnSide low .bottom f)
    (hhigh : M.EdgeAtAtomOnSide high .top f) : M.edgeForm f = .bond := by
  classical
  obtain ⟨p, -, hps, hpe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hlow
  obtain ⟨q, -, hqs, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hhigh
  have hne : p ≠ q := by
    intro hEq
    rw [hEq, hqs] at hps
    exact Side.noConfusion hps
  have hsub : ({p, q} : Finset M.Port) ⊆ M.portsOfEdge f := by
    intro r hr
    rcases Finset.mem_insert.mp hr with hEq | hEq
    · rw [hEq]
      exact (M.mem_portsOfEdge f p).mpr hpe
    · rw [Finset.mem_singleton] at hEq
      rw [hEq]
      exact (M.mem_portsOfEdge f q).mpr hqe
  have hcard : 2 ≤ (M.portsOfEdge f).card := by
    calc (2 : ℕ) = ({p, q} : Finset M.Port).card :=
          (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  cases hform : M.edgeForm f with
  | bond => rfl
  | nonemptyEnd status =>
      exfalso
      have hone := hpath.nonemptyEndArity f status hform
      omega
  | emptyEnd =>
      exfalso
      have hzero := hpath.emptyEndArity f hform
      omega

/-- **No serial passage above a bond running from `Y` down into `M~_zD`.**

Such a passage would happen at the parent endpoint of the bond, which lies in
`Y` and hence in the zone `Y u M~_zU`; the `topSegment` clause of
`Opt1Geometry` would then confine the whole maximal ov-segment to
`Y u M~_zU`, which the `M~_zD` endpoint is not in.  This is the half of
`usv_eq_of_sameSegment` that survives the move from `M~_zU` to `Y`: the other
half fails, because `Y` lies in the zone `Y u V` as well, so the
`bottomSegment` clause excludes nothing at the `M~_zD` endpoint. -/
theorem ord_not_oSerialNext_of_parentAtom {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge} (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    (g : M.Edge) : ¬ M.OSerialNext e.1 g := by
  intro hnext
  have hsame : M.SameMaximalOvSegment e.1 g :=
    M.sameMaximalOvSegment_of_oSerialNext hnext
  obtain ⟨o, -, hser⟩ := hnext
  have ho : o = C.hbond.parentAtom e :=
    hpath.eq_atom_of_edgeAtAtomOnSide hser.1
      (C.hbond.parentVia_endpoints e).2.1
  obtain ⟨q, hqa, hqs, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hser.2.1
  have hzone : M.portAtom q ∈ C.upZone := by
    rw [hqa, ho, Opt1Setup.upZone]
    exact Finset.mem_union_left _ hpar
  have hsub : M.segmentAtoms (M.portEdge q) ⊆ C.upZone :=
    hgeom.topSegment q hzone hqs
  rw [hqe, ← M.segmentAtoms_congr hsame] at hsub
  exact usv_thin_zetaD_not_mem_upZone hgeom hchild
    (hsub (tc15_childAtom_mem_segmentAtoms C.hbond e))

/-- **The bond `e` is the TOP edge of its maximal ov-segment**, whenever its
parent endpoint lies in `Y` and its child endpoint in `M~_zD`: every edge of
the segment reaches `e` by serial passages going up.  The linearity of a
maximal ov-segment is `reflTransGen_oSerialNext_total` of `SegmentLinear`. -/
theorem ord_reflTransGen_oSerialNext_top {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge} (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    {f : M.Edge} (hsame : M.SameMaximalOvSegment e.1 f) :
    Relation.ReflTransGen M.OSerialNext f e.1 := by
  rcases M.reflTransGen_oSerialNext_total hpath hsame with hup | hdown
  · rcases Relation.ReflTransGen.cases_head hup with hEq | ⟨g, hstep, -⟩
    · subst hEq
      exact Relation.ReflTransGen.refl
    · exact absurd hstep
        (ord_not_oSerialNext_of_parentAtom hpath hgeom hpar hchild g)
  · exact hdown

/-- **Every edge of the segment that hangs above an atom is a bond.**  It is
either `e` itself, or it has a serial passage above it, and then it carries a
port on each side. -/
theorem ord_edgeForm_eq_bond_of_segment_top {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge} (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    {f : M.Edge} (hsame : M.SameMaximalOvSegment e.1 f) {a : M.Atom}
    (ha : M.EdgeAtAtomOnSide a .top f) : M.edgeForm f = .bond := by
  by_cases hEq : f = e.1
  · rw [hEq]
    exact e.2
  · have hchain :=
      ord_reflTransGen_oSerialNext_top hpath hgeom hpar hchild hsame
    rcases Relation.ReflTransGen.cases_head hchain with hEq' | ⟨g, hstep, -⟩
    · exact absurd hEq' hEq
    · obtain ⟨o, -, hser⟩ := hstep
      exact ord_edgeForm_eq_bond_of_sides hpath hser.1 ha

/-- **A C-atom of the segment that hangs above one of its edges is the parent
endpoint of `e`.**  A serial passage above that edge would happen at this very
atom, which is not an O-atom, so the edge is the top edge of the segment and
hence `e` itself. -/
theorem ord_eq_parentAtom_of_segment_bottom {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge} (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    {f : M.Edge} (hsame : M.SameMaximalOvSegment e.1 f) {a : M.Atom}
    (ha : M.EdgeAtAtomOnSide a .bottom f) (hC : M.atomKind a = .C) :
    a = C.hbond.parentAtom e := by
  have hchain := ord_reflTransGen_oSerialNext_top hpath hgeom hpar hchild hsame
  rcases Relation.ReflTransGen.cases_head hchain with hEq | ⟨g, hstep, -⟩
  · rw [hEq] at ha
    exact hpath.eq_atom_of_edgeAtAtomOnSide ha
      (C.hbond.parentVia_endpoints e).2.1
  · exfalso
    obtain ⟨o, hO, hser⟩ := hstep
    have hoa : o = a := hpath.eq_atom_of_edgeAtAtomOnSide hser.1 ha
    rw [hoa, hC] at hO
    exact AtomKind.noConfusion hO

/-- **Definition 8.3(1) at the `Y` endpoint**: the parent endpoint of a bond
running from `Y` down into `M~_zD` is a C-atom, because at an O-atom the
serial partner of Definition 3.1(4) above the bond exists and would extend the
maximal ov-segment out of `Y u M~_zU`.

This is the exact analogue of `usv_parentAtom_kind_c`; its companion
`usv_childAtom_kind_c` has NO analogue here, see
`ord_not_oSerialNext_of_parentAtom`. -/
theorem ord_parentAtom_kind_c {C : M.Opt1Setup}
    (hpath : M.LinePathWellFormed) (hgeom : M.Opt1Geometry C)
    {e : M.BondEdge} (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.atomKind (C.hbond.parentAtom e) = .C := by
  cases hkind : M.atomKind (C.hbond.parentAtom e) with
  | C => rfl
  | O =>
      exfalso
      obtain ⟨upper, hserial⟩ := M.exists_serialAt_upper hpath
        (C.hbond.parentVia_endpoints e).2.1
      exact ord_not_oSerialNext_of_parentAtom hpath hgeom hpar hchild upper
        ⟨C.hbond.parentAtom e, hkind, hserial⟩

/-- **Definition 8.2 and Figure 12**, printed page 68: in a regular molecule
the serial partner above a fixed end at an O-atom is a free end.

Definition 8.2 makes the fixed end one member of a simple pair; the other
member is serial with it at the atom, and the serial passage of one particle
line at one atom is unique (`serialAt_unique_of_same_line`).  The alternative
in which the fixed end is the UPPER member is impossible, since it would put
the fixed end on both sides of the atom and hence make it a bond. -/
theorem ord_edgeForm_eq_free_of_fixed_serial (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {a : M.Atom} (hO : M.atomKind a = .O)
    {lower upper : M.Edge} (hser : M.SerialAt a lower upper)
    (hfix : M.edgeForm lower = .nonemptyEnd .fixed) :
    M.edgeForm upper = .nonemptyEnd .free := by
  obtain ⟨g, hgfree, hpair⟩ := M.exists_free_of_fixed_at_oAtom hreg hO
    (e := lower) ⟨M.mem_edgesAtAtom_of_edgeAtAtomOnSide hser.1, hfix⟩
  rcases hpair with hlow | hhigh
  · rw [(M.serialAt_unique_of_same_line hpath hser hlow rfl).2]
    exact hgfree
  · exfalso
    have hbond : M.edgeForm lower = .bond :=
      ord_edgeForm_eq_bond_of_sides hpath hser.1 hhigh.2.1
    rw [hbond] at hfix
    exact EdgeForm.noConfusion hfix

/-- **Definition 8.2 read downwards**: in a regular molecule the serial
partner below a BOND at an O-atom is not a fixed end, since Figure 12 forbids
a fixed end serial with a bond. -/
theorem ord_edgeForm_ne_fixed_of_serial_bond (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {a : M.Atom} (hO : M.atomKind a = .O)
    {lower upper : M.Edge} (hser : M.SerialAt a lower upper)
    (hbond : M.edgeForm upper = .bond) :
    M.edgeForm lower ≠ .nonemptyEnd .fixed := by
  intro hfix
  rw [ord_edgeForm_eq_free_of_fixed_serial hpath hreg hO hser hfix] at hbond
  exact EdgeForm.noConfusion hbond

/-- **The two segment ports of an O-atom of a maximal ov-segment.**

An O-atom of a maximal ov-segment carries one bottom port and one top port of
that segment, and the two are serial at it: the serial partner supplied by
Definition 3.1(4) lies in the same segment precisely because the atom is an
O-atom.  This is the interior picture that `SegmentOrder` records. -/
theorem ord_exists_serial_ports (hpath : M.LinePathWellFormed) {f : M.Edge}
    {a : M.Atom} (ha : a ∈ M.segmentAtoms f) (hO : M.atomKind a = .O) :
    ∃ pb pt : M.Port, M.portAtom pb = a ∧ M.portSide pb = .bottom ∧
      M.portAtom pt = a ∧ M.portSide pt = .top ∧
      M.SameMaximalOvSegment f (M.portEdge pb) ∧
      M.SameMaximalOvSegment f (M.portEdge pt) ∧
      M.SerialAt a (M.portEdge pb) (M.portEdge pt) := by
  classical
  obtain ⟨p, hpa, hsame⟩ := (M.mem_segmentAtoms f a).mp ha
  cases hside : M.portSide p with
  | bottom =>
      have hinc : M.EdgeAtAtomOnSide a .bottom (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, hside, rfl⟩
      obtain ⟨upper, hser⟩ := M.exists_serialAt_upper hpath hinc
      obtain ⟨q, hqa, hqs, hqe⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp hser.2.1
      refine ⟨p, q, hpa, hside, hqa, hqs, hsame, ?_, ?_⟩
      · rw [hqe]
        exact hsame.trans
          (M.sameMaximalOvSegment_of_oSerialNext ⟨a, hO, hser⟩)
      · rw [hqe]
        exact hser
  | top =>
      have hinc : M.EdgeAtAtomOnSide a .top (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, hside, rfl⟩
      obtain ⟨lower, hser⟩ := M.exists_serialAt_lower hpath hinc
      obtain ⟨q, hqa, hqs, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hser.1
      refine ⟨q, p, hqa, hqs, hpa, hside, ?_, hsame, ?_⟩
      · rw [hqe]
        exact hsame.trans (M.sameMaximalOvSegment_symm
          (M.sameMaximalOvSegment_of_oSerialNext ⟨a, hO, hser⟩))
      · rw [hqe]
        exact hser

/-- **The OTHER serial pair at an O-atom carries at most one fixed end.**

Let `pb` and `pt` be the serial ports of one particle line at an O-atom, and
let `qb` and `qt` be a bottom and a top port there that are not `pb` and `pt`.
Then `qb` and `qt` are serial as well, so if `qb` carries a fixed end then
`qt` carries a free end: by Definition 8.2 when their maximal ov-segment is
intact, and by the simple pair of Definition 8.3(2b) when it is broken.

This is the step that stops the deg-2 loops of Option 1 at the interior
O-atoms of the ov-segment of `e`. -/
theorem ord_portForm_ne_fixed_of_other_pair (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) {a : M.Atom} (hO : M.atomKind a = .O)
    {pb pt qb qt : M.Port} (hpba : M.portAtom pb = a)
    (hpta : M.portAtom pt = a) (hpts : M.portSide pt = .top)
    (hser : M.SerialAt a (M.portEdge pb) (M.portEdge pt))
    (hqba : M.portAtom qb = a) (hqbs : M.portSide qb = .bottom)
    (hqta : M.portAtom qt = a) (hqts : M.portSide qt = .top)
    (hqbne : qb ≠ pb) (hqtne : qt ≠ pt) {S : Finset M.Atom}
    (hfix : M.portForm S qb = .nonemptyEnd .fixed) :
    M.portForm S qt ≠ .nonemptyEnd .fixed := by
  classical
  have hqbinc : M.EdgeAtAtomOnSide a .bottom (M.portEdge qb) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨qb, hqba, hqbs, rfl⟩
  obtain ⟨u, hu⟩ := M.exists_serialAt_upper hpath hqbinc
  obtain ⟨r, hra, hrs, hre⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hu.2.1
  have hrne : r ≠ pt := by
    intro hEq
    refine hqbne ?_
    have hline : M.lineOfEdge (M.portEdge qb) =
        M.lineOfEdge (M.portEdge pb) := by
      rw [hu.2.2, ← hre, hEq, hser.2.2]
    have hedge := (M.serialAt_unique_of_same_line hpath hu hser hline).1
    exact M.portEdge_injOn_portsAtAtom hpath hacyclic a (by simp [hqba])
      (by simp [hpba]) hedge
  have hptmem : pt ∈ M.topPortsAt a :=
    (M.mem_topPortsAt a pt).mpr ⟨hpta, hpts⟩
  have hcard : ((M.topPortsAt a).erase pt).card ≤ 1 := by
    have hc := Finset.card_erase_of_mem hptmem
    rw [M.card_topPortsAt htop a] at hc
    omega
  have hrqt : r = qt :=
    Finset.card_le_one.mp hcard r
      (Finset.mem_erase.mpr
        ⟨hrne, (M.mem_topPortsAt a r).mpr ⟨hra, hrs⟩⟩)
      qt (Finset.mem_erase.mpr
        ⟨hqtne, (M.mem_topPortsAt a qt).mpr ⟨hqta, hqts⟩⟩)
  have hqte : M.portEdge qt = u := by rw [← hrqt]; exact hre
  have hsameq : M.SameMaximalOvSegment (M.portEdge qb) (M.portEdge qt) := by
    rw [hqte]
    exact M.sameMaximalOvSegment_of_oSerialNext ⟨a, hO, hu⟩
  by_cases hint : M.SegmentIntact S (M.portEdge qb)
  · have hfixedge : M.edgeForm (M.portEdge qb) = .nonemptyEnd .fixed := by
      rw [← M.portForm_of_intact hint]
      exact hfix
    have hfree : M.edgeForm u = .nonemptyEnd .free :=
      ord_edgeForm_eq_free_of_fixed_serial hpath hreg hO hu hfixedge
    rw [M.portForm_of_intact ((M.segmentIntact_congr S hsameq).mp hint), hqte,
      hfree]
    exact fun h => EdgeForm.noConfusion h EndStatus.noConfusion
  · have hbroken : ¬ M.SegmentIntact S (M.portEdge qt) := fun h =>
      hint ((M.segmentIntact_congr S hsameq).mpr h)
    rw [M.portForm_of_broken_oAtom_top hbroken (by rw [hqta]; exact hO) hqts]
    exact fun h => EdgeForm.noConfusion h EndStatus.noConfusion

/-- **The printed deg-2 clause of page 149 at the O-atoms of the segment.**

While the maximal ov-segment of `e` is intact, an O-atom of it carries a top
port of the segment, whose edge is a bond, and a bottom port of the segment,
whose edge is not a fixed end by Definition 8.2.  Of the two remaining ports
at most one carries a fixed end, by
`ord_portForm_ne_fixed_of_other_pair`.  So such an atom has degree at least
three and neither deg-2 loop of Option 1 can cut it. -/
theorem ord_three_le_degreeIn_oAtom (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    {S : Finset M.Atom} (hintact : M.SegmentIntact S e.1) {a : M.Atom}
    (ha : a ∈ M.segmentAtoms e.1) (hO : M.atomKind a = .O) :
    3 ≤ M.degreeIn S a := by
  classical
  obtain ⟨pb, pt, hpba, hpbs, hpta, hpts, hpbseg, hptseg, hser⟩ :=
    ord_exists_serial_ports hpath ha hO
  have hptinc : M.EdgeAtAtomOnSide a .top (M.portEdge pt) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt, hpta, hpts, rfl⟩
  have hptbond : M.edgeForm (M.portEdge pt) = .bond :=
    ord_edgeForm_eq_bond_of_segment_top hpath hgeom hpar hchild hptseg hptinc
  have hptnf : M.portForm S pt ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_of_intact ((M.segmentIntact_congr S hptseg).mp hintact),
      hptbond]
    exact fun h => EdgeForm.noConfusion h
  have hpbnf : M.portForm S pb ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_of_intact ((M.segmentIntact_congr S hpbseg).mp hintact)]
    exact ord_edgeForm_ne_fixed_of_serial_bond hpath hreg hO hser hptbond
  have hptmem : pt ∈ M.topPortsAt a :=
    (M.mem_topPortsAt a pt).mpr ⟨hpta, hpts⟩
  have hpbmem : pb ∈ M.bottomPortsAt a :=
    (M.mem_bottomPortsAt a pb).mpr ⟨hpba, hpbs⟩
  have hcardT : ((M.topPortsAt a).erase pt).card ≤ 1 := by
    have hc := Finset.card_erase_of_mem hptmem
    rw [M.card_topPortsAt htop a] at hc
    omega
  have hcardB : ((M.bottomPortsAt a).erase pb).card ≤ 1 := by
    have hc := Finset.card_erase_of_mem hpbmem
    rw [M.card_bottomPortsAt hbottom a] at hc
    omega
  have hfixcard : (M.fixedPortsIn S a).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro q₁ h₁ q₂ h₂
    rw [M.mem_fixedPortsIn] at h₁ h₂
    have hne1t : q₁ ≠ pt := fun hEq => hptnf (hEq ▸ h₁.2)
    have hne2t : q₂ ≠ pt := fun hEq => hptnf (hEq ▸ h₂.2)
    have hne1b : q₁ ≠ pb := fun hEq => hpbnf (hEq ▸ h₁.2)
    have hne2b : q₂ ≠ pb := fun hEq => hpbnf (hEq ▸ h₂.2)
    cases hs1 : M.portSide q₁ with
    | bottom =>
        cases hs2 : M.portSide q₂ with
        | bottom =>
            exact Finset.card_le_one.mp hcardB q₁
              (Finset.mem_erase.mpr
                ⟨hne1b, (M.mem_bottomPortsAt a q₁).mpr ⟨h₁.1, hs1⟩⟩)
              q₂ (Finset.mem_erase.mpr
                ⟨hne2b, (M.mem_bottomPortsAt a q₂).mpr ⟨h₂.1, hs2⟩⟩)
        | top =>
            exact absurd h₂.2 (ord_portForm_ne_fixed_of_other_pair hpath
              hacyclic hreg htop hO hpba hpta hpts hser h₁.1 hs1 h₂.1 hs2
              hne1b hne2t h₁.2)
    | top =>
        cases hs2 : M.portSide q₂ with
        | bottom =>
            exact absurd h₁.2 (ord_portForm_ne_fixed_of_other_pair hpath
              hacyclic hreg htop hO hpba hpta hpts hser h₂.1 hs2 h₁.1 hs1
              hne2b hne1t h₂.2)
        | top =>
            exact Finset.card_le_one.mp hcardT q₁
              (Finset.mem_erase.mpr
                ⟨hne1t, (M.mem_topPortsAt a q₁).mpr ⟨h₁.1, hs1⟩⟩)
              q₂ (Finset.mem_erase.mpr
                ⟨hne2t, (M.mem_topPortsAt a q₂).mpr ⟨h₂.1, hs2⟩⟩)
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  omega

/-- **The printed deg-2 clause of page 149 at the C-atoms of the segment that
lie outside `Y`.**

A C-atom of the segment either hangs above one of its edges, and is then the
parent endpoint of `e` and so lies in `Y`, or hangs below one, and that edge
is a bond; in the second case the C-bottom fixed-end clause of Proposition
12.15(3a) leaves the atom at most one fixed end, hence degree at least
three. -/
theorem ord_three_le_degreeIn_cAtom (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {e : M.BondEdge}
    (hpar : C.hbond.parentAtom e ∈ C.Ycomp)
    (hchild : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    {S X : Finset M.Atom} (hmono : M.NoCBottomFixedEndIn S X)
    (hintact : M.SegmentIntact S e.1) {a : M.Atom}
    (ha : a ∈ M.segmentAtoms e.1) (haX : a ∈ X) (hC : M.atomKind a = .C)
    (hY : a ∉ C.Ycomp) : 3 ≤ M.degreeIn S a := by
  classical
  obtain ⟨p, hpa, hsame⟩ := (M.mem_segmentAtoms e.1 a).mp ha
  cases hside : M.portSide p with
  | bottom =>
      exfalso
      have hinc : M.EdgeAtAtomOnSide a .bottom (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, hside, rfl⟩
      have heq : a = C.hbond.parentAtom e :=
        ord_eq_parentAtom_of_segment_bottom hpath hgeom hpar hchild hsame hinc
          hC
      rw [heq] at hY
      exact hY hpar
  | top =>
      have hinc : M.EdgeAtAtomOnSide a .top (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, hside, rfl⟩
      have hbond := ord_edgeForm_eq_bond_of_segment_top hpath hgeom hpar
        hchild hsame hinc
      refine srv_three_le_degreeIn_of_topPort M htop hbottom hmono haX hC p
        hpa hside ?_
      rw [M.portForm_of_intact ((M.segmentIntact_congr S hsame).mp hintact),
        hbond]
      exact fun h => EdgeForm.noConfusion h

/-- **The printed deg-2 clause of page 149 for the bonds running from `Y` down
into `M~_zD`, with NO residual left over.**

The three cases are the C-atoms of the maximal ov-segment that lie in `Y`,
which carry no fixed end at all and have degree four
(`srv_degreeIn_eq_four_of_cAtom_Ycomp`); its C-atoms outside `Y`, which hang
below a bond of the segment and are covered by the C-bottom fixed-end clause
of Proposition 12.15(3a) (`ord_three_le_degreeIn_cAtom`); and its O-atoms,
which are covered by Definition 8.2 (`ord_three_le_degreeIn_oAtom`).

This discharges `srvSegmentNoDegTwo` outright, so the hypothesis
`srvSegmentResidualDegTwo` of `srv_segmentNoDegTwo_of_residual` is not needed
by anything. -/
theorem ord_segmentNoDegTwo (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) :
    srvSegmentNoDegTwo M C := by
  classical
  intro e hpar hchild st hreach hintact a ha hst
  have hmono := opt1_monoInvariant_of_reaches M hpath hacyclic hreg htop
    hbottom hgeom hreach hinit
  cases hkind : M.atomKind a with
  | C =>
      by_cases hY : a ∈ C.Ycomp
      · have h4 := srv_degreeIn_eq_four_of_cAtom_Ycomp M htop hbottom hmono
          hst hY hkind
        omega
      · have hzone : a ∈ st.remaining ∩ C.downZone :=
          Finset.mem_inter.mpr
            ⟨hst, srv_segmentAtoms_subset_downZone hgeom hpar ha⟩
        have h3 := ord_three_le_degreeIn_cAtom hpath htop hbottom hgeom hpar
          hchild hmono.noBottom hintact ha hzone hkind hY
        omega
  | O =>
      have h3 := ord_three_le_degreeIn_oAtom hpath hacyclic hreg htop hbottom
        hgeom hpar hchild hintact ha hkind
      omega

/-- **The first printed survival sentence of page 149 for the bonds running
from `Y` down into `M~_zD`, with no remainder**: in every state that an
execution of Definition 12.14, Option 1, reaches from `opt1Start`, every such
bond still has its whole maximal ov-segment inside the surviving molecule.
`M.Opt1Reaches` is `Relation.ReflTransGen`, so this covers the zero-step run
too; no terminating state is asked for.

This is `srv_segmentSurvives_of_reaches` with its deg-2 hypothesis proved
rather than assumed. -/
theorem ord_segmentSurvives_of_reaches (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) {fin : Opt1State M}
    (hreach : M.Opt1Reaches C (opt1Start C) fin) :
    tc15SegmentSurvives M C.hbond C.refinement C.zetaD C.Ycomp
      fin.remaining :=
  srv_segmentSurvives_of_reaches hgeom
    (ord_segmentNoDegTwo hpath hacyclic hreg htop hbottom hgeom hinit) hreach

/-- **The residual `srvSegmentResidualDegTwo` itself, discharged.**

The residual asks for degree not two at the atoms of the maximal ov-segment of
`e` in every state Option 1 reaches, WITHOUT assuming the segment intact
there.  It holds all the same, because `ord_segmentSurvives_of_reaches` shows
that the segment IS intact in every such state, and `ord_segmentNoDegTwo` then
applies.  The disjunct that names the residual atoms - the O-atoms of the
segment and its C-atoms outside `Y` other than the `M~_zD` endpoint of `e` -
is not used at all: the conclusion holds at every atom of the segment.

Together with `srv_segmentNoDegTwo_of_residual` this closes the last
hypothesis of the first printed survival sentence of page 149 for the `Y`
bonds. -/
theorem ord_segmentResidualDegTwo (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) :
    srvSegmentResidualDegTwo M C := by
  intro e hpar hchild st hreach a ha hst _
  exact ord_segmentNoDegTwo hpath hacyclic hreg htop hbottom hgeom hinit e
    hpar hchild st hreach
    (ord_segmentSurvives_of_reaches hpath hacyclic hreg htop hbottom hgeom
      hinit hreach e hpar hchild) a ha hst

/-- **Both printed survival sentences of page 149 for one execution of Option
1**, for the bonds running from `Y` down into `M~_zD`.

What is left of them after this is the printed case split in its affected
form `srvDownComponentAffected` alone: the deg-2 clause that
`srv_survives_and_stays` still carries is now proved.  Gap 2(d) of the header
says why the case split is carried in that form and not as
`srvDownComponentDichotomy`, which at an execution is equivalent to the
second conjunct of this conclusion. -/
theorem ord_survives_and_stays (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) {fin : Opt1State M}
    (hreach : M.Opt1Reaches C (opt1Start C) fin)
    (haffY : srvDownComponentAffected M C fin.remaining) :
    tc15SegmentSurvives M C.hbond C.refinement C.zetaD C.Ycomp
        fin.remaining ∧
      tc15DownComponentStays M C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
        fin.remaining :=
  ⟨ord_segmentSurvives_of_reaches hpath hacyclic hreg htop hbottom hgeom hinit
      hreach,
    srv_downComponentStays_of_dichotomy M
      (srv_downComponentDichotomy_of_affected M hpath htop hbottom haffY)⟩

/-! ## The two main theorems at a real execution of Option 1

The declarations of this section compose the route that the sections above
build piece by piece: they instantiate the two main theorems at a state that
an execution of Definition 12.14, Option 1, reaches from `opt1Start`.  Of the
two printed survival sentences of page 149, the FIRST - "each cutting in
Option 1 (ii) cannot break the maximal ov-segment containing `e`" - is read
off that execution and not assumed.  The SECOND is not: it comes from the
printed case split, carried as `srvDownComponentAffected` and
`usvUpCrossingAffected`, whose affected branch implies it through Remark
10.6.  Gap 2(d) of the header states what that costs, and states it in the
sharpest available form: over `srvDownComponentDichotomy` and
`usvUpCrossingDichotomy` these theorems would assume exactly their own
conclusions, which is why they are not stated over those.

`M.Opt1Reaches` is `Relation.ReflTransGen`, so unless a theorem here carries
`fin.stage = .finished` it speaks of the zero-step run too, in which nothing
has been cut; only `vac_udConnectionBound_of_opt1Run` carries that
hypothesis, and it carries it because `opt1UDMolecule` needs it.

They stand here, at the end of the file, because
`vac_attachedSurvives_of_reaches` needs `ord_survives_and_stays`, which is
the last declaration of the `ord` section above. -/

/-- **`vacAttachedSurvives` for a state that an execution of Option 1
reaches.**

`vac_attachedSurvives_of_parts` splits the predicate along the two printed
cases of page 149, and both halves are available here:
`ord_survives_and_stays` for the bonds whose `M_U` endpoint lies in `Y`, and
`usv_upCrossingSurvives_of_reaches` for the bonds whose `M_U` endpoint lies
in `M~_zU`.

WHAT IS AND IS NOT DISCHARGED.  The FIRST printed sentence, "each cutting in
Option 1 (ii) cannot break the maximal ov-segment containing `e`" (printed
page 149), holds here of the execution and is not assumed; that is the whole
of the `srv`, `usv` and `ord` work.  The SECOND does not.  It enters through
the printed case split of page 149, carried as `srvDownComponentAffected` and
`usvUpCrossingAffected` - the printed "if the component `X` is not affected
by the cuttings in Option 1 (i.e. no atom in `X` is cut, and no fixed end is
created at atoms in `X`) ... if `X` is affected", in the printed MEANING of
"affected", with the degree branch derived from Remark 10.6.  Those
hypotheses IMPLY this conclusion, so the second sentence still rests on an
assumption at least as strong as itself; gaps 2(b), 2(c) and 2(d) of the
header say exactly how strong, and why the two `*Dichotomy` forms - which at
an execution are EQUIVALENT to this conclusion - are not the ones carried.

The wording "this component within `W` must stay in `M_D` instead of being
included in `M_U`" is printed page 148 ONLY, inside the proof of (3b), where
it is a consequence of that proof's goodness claim; page 149 justifies the
survival of `e` by the different sentence "Since the component `X` has at
least one bond connecting to `M~_zU u Y` and is thus not cut as free in
Option 1 (iii)".  The printed direction of implication is the opposite of
this file's: page 148 derives "stays in `M_D`" from goodness, while here
"stays in `M_D`" is assumed and goodness is taken separately from `halt`.

The DISCLOSURE of gap 2 applies unchanged: what this predicate amounts to,
under the hypotheses the main theorem carries beside it, is
`usv_attachedSurvives_iff_isConnection`.

`M.Opt1Reaches` is `Relation.ReflTransGen`, so `hreach` is satisfied by the
zero-step run; this theorem asks for no terminating state. -/
theorem vac_attachedSurvives_of_reaches (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) {fin : Opt1State M}
    (hreach : M.Opt1Reaches C (opt1Start C) fin)
    (haffY : srvDownComponentAffected M C fin.remaining)
    (haffU : usvUpCrossingAffected M C fin.remaining) (p : M.Line) :
    vacAttachedSurvives M C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
      fin.remaining p := by
  obtain ⟨hseg, hstay⟩ := ord_survives_and_stays hpath hacyclic hreg htop
    hbottom hgeom hinit hreach haffY
  exact vac_attachedSurvives_of_parts hseg hstay
    (usv_upCrossingSurvives_of_reaches M hpath hacyclic hreg htop hbottom
      hgeom hinit hreach haffU) p

/-- **Proposition 12.15(3c) at a state that an execution of Option 1
reaches**, through the printed case split of page 149.

This is `tc15_udConnectionBound_of_entryExitPath` instantiated at
`state := fin.remaining` for `M.Opt1Reaches C (opt1Start C) fin`.  The
line-up with `C : M.Opt1Setup` is field by field and needs no equation:
`hbond := C.hbond`, `data := C.layers`, `Rf := C.refinement`,
`zetaD := C.zetaD`, `zetaU := C.zetaU` and `Y := C.Ycomp`.  Two of the
theorem's hypotheses are then fields of `Opt1Geometry` outright - `hYsub` is
`ycomp_subset` and `hparent` is `parentThin` - and the survival hypothesis
`hsurv` is `vac_attachedSurvives_of_reaches`.

`M.Opt1Reaches` is `Relation.ReflTransGen` and no `fin.stage = .finished` is
asked for here, so `hreach` holds of the zero-step run as well: this is a
statement about any reachable state, not about a terminating execution.

Of the two printed survival sentences of page 149, `hsurv` discharges the
first from the execution; the second is not discharged, it comes from
`haffY` and `haffU` - see `vac_attachedSurvives_of_reaches` and gap 2(d).

What stays assumed is what the header's gap list already enumerates: the
printed case split `hsplit`, the printed case split inside the survival step
(`haffY`, `haffU`), Proposition 12.15(3b) as `halt`, the three clauses
about `Y`, `hRemark`, and the selection data `sel` together with the two
hypotheses that tie it to `C`.  Those two deserve naming: `hzD` identifies
`C.zetaD` with Definition 12.12(3)'s `zD`, and `hZU` only places `C.zetaU`
strictly above `sel.upper.zetaZero` - nothing here identifies `C.zetaU` with
Definition 12.12(2)'s `zU`; see gap 10 of the header.  The conclusion is
`U.UDConnectionBound (sel.rhoThird : ℝ)` with `sel.rhoThird : ℕ`, which may
be `0`; gap 11 says what that costs. -/
theorem tc15_udConnectionBound_of_opt1Reaches (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) {fin : Opt1State M}
    (hreach : M.Opt1Reaches C (opt1Start C) fin)
    (haffY : srvDownComponentAffected M C fin.remaining)
    (haffU : usvUpCrossingAffected M C fin.remaining)
    {gamma : ℕ} {K : LayerSelectionConstants} {U : M.UDMolecule C.hbond}
    (halt : U.DownComponentAlternative)
    (hup : U.up = M.udUpSet C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
      fin.remaining)
    (hdown : U.down = M.udDownSet C.hbond C.refinement C.zetaD C.zetaU
      C.Ycomp fin.remaining)
    (sel : Definition1212 C.layers C.hbond C.refinement gamma K)
    (hK : C1215Constants C.layers.bounds gamma K)
    (hzD : sel.zetaD = some C.zetaD)
    (hRemark : c1215Remark105 M
      (C.refinement.atomsThinIcc C.zetaD sel.upper.zetaZero))
    (hZU : sel.upper.zetaZero.Lt C.zetaU)
    (hcapture : tc15YCapturesLine M C.refinement C.zetaD C.zetaU C.Ycomp
      sel.upper.lineSet)
    (hYclosed : tc15YComponentClosed M C.refinement C.zetaD C.zetaU C.Ycomp)
    (hYuniq : tc15YMeetsUniqueLine M C.Ycomp sel.upper.lineSet)
    (hsplit : ∀ p ∈ c1215S3 sel.upper C.zetaD,
      vacEntryPathOrLineCrossing M C.hbond C.refinement C.zetaD
        sel.upper.zetaZero C.zetaU p) :
    U.UDConnectionBound (sel.rhoThird : ℝ) :=
  tc15_udConnectionBound_of_entryExitPath halt hup hdown sel hK hzD hRemark
    hZU hgeom.ycomp_subset hcapture hYclosed hYuniq hgeom.parentThin
    (fun p _ => vac_attachedSurvives_of_reaches hpath hacyclic hreg htop
      hbottom hgeom hinit hreach haffY haffU p) hsplit

/-- **Proposition 12.15(3c) at a state that an execution of Option 1
reaches**, through the printed first case of page 149 alone.

This is `vac_udConnectionBound_of_lineCrossing` instantiated at
`state := fin.remaining` for `M.Opt1Reaches C (opt1Start C) fin`, with the
same field by field line-up as `tc15_udConnectionBound_of_opt1Reaches`.  Here
the survival input is `usv_lineCrossesToUpStays_of_reaches`, so the two
printed sentences of page 149 are asked of the ONE bond that the printed
first case produces for each line of `S3`; the hypotheses that only the path
alternative needs - `hparent`, `hcapture`, `hYclosed` - and the case split
for the `Y` bonds are all gone with it.

Of those two sentences the first is read off the execution; the second is
not, it comes from `haffU`.  No `fin.stage = .finished` is asked for, and
`M.Opt1Reaches` is `Relation.ReflTransGen`, so the zero-step run satisfies
`hreach`: this is not a statement about a terminating execution.

The remaining hypothesis `hcross` is the printed first case itself, which
gap 1(b) of the header says is not derived here; when `zD` is the highest
thin layer below `zU` it is the whole of the printed case split, by
`vac_pathOrCrossing_iff_of_eq`.  `sel.rhoThird : ℕ` may be `0`, at which
value the conclusion holds of every UD molecule; see gap 11. -/
theorem vac_udConnectionBound_of_opt1Reaches (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) {fin : Opt1State M}
    (hreach : M.Opt1Reaches C (opt1Start C) fin)
    (haffU : usvUpCrossingAffected M C fin.remaining)
    {gamma : ℕ} {K : LayerSelectionConstants} {U : M.UDMolecule C.hbond}
    (halt : U.DownComponentAlternative)
    (hup : U.up = M.udUpSet C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
      fin.remaining)
    (hdown : U.down = M.udDownSet C.hbond C.refinement C.zetaD C.zetaU
      C.Ycomp fin.remaining)
    (sel : Definition1212 C.layers C.hbond C.refinement gamma K)
    (hK : C1215Constants C.layers.bounds gamma K)
    (hzD : sel.zetaD = some C.zetaD)
    (hRemark : c1215Remark105 M
      (C.refinement.atomsThinIcc C.zetaD sel.upper.zetaZero))
    (hZU : sel.upper.zetaZero.Lt C.zetaU)
    (hYuniq : tc15YMeetsUniqueLine M C.Ycomp sel.upper.lineSet)
    (hcross : ∀ p ∈ c1215S3 sel.upper C.zetaD,
      vacLineCrossesToUp M C.hbond C.refinement C.zetaD C.zetaU p) :
    U.UDConnectionBound (sel.rhoThird : ℝ) :=
  vac_udConnectionBound_of_lineCrossing halt hup hdown sel hK hzD hRemark hZU
    hgeom.ycomp_subset hYuniq
    (fun p hp => usv_lineCrossesToUpStays_of_reaches hpath hacyclic hreg htop
      hbottom hgeom hinit hreach haffU (hcross p hp))

/-- **Proposition 12.15(3c) for the UD molecule that the execution of Option
1 builds**, through the printed first case of page 149.

This is `vac_udConnectionBound_of_opt1Reaches` at
`U := opt1UDMolecule ...`, the `M_UD` of `Option1Run`: its hypotheses `hup`
and `hdown` are then discharged by `tc15_opt1UDMolecule_up` and
`tc15_opt1UDMolecule_down`, which hold by `rfl`.  So nothing is left free
here about the molecule the conclusion speaks of - the printed "after Option
1, the molecule `M_UD` consists of parts of `M~_zU`, parts of `M~_zD`, and
`Y`", printed page 147 - and the first printed survival sentence of page 149
is still read off the execution.  The SECOND is not: it comes from `haffU`,
and gap 2(d) of the header says what that hypothesis is worth.  Over
`usvUpCrossingDichotomy` this theorem would assume its own conclusion, and
that is proved, for this very `opt1UDMolecule`, by the probe named in gap
2(d).

This is the one declaration of the final section that does carry
`hs : fin.stage = .finished`, so of the file's end points it alone speaks of
a terminating execution - and it carries `hs` because `opt1UDMolecule` needs
it, not because the survival argument does.

The price is the rest of the hypothesis list of `opt1UDMolecule`: `hinv`,
the printed forest facts about `M~_zU`, `Y` and `M~_zD` before Option 1, and
the two one-bond clauses of printed page 148 in the structural form
`ForestUnionUniqueAttachment`.  Those are inputs of `Option1Run`, assumed
there and not proved.  Proposition 12.15(3b) still enters as `halt`; gap 6 of
the header says why `opt1_downComponent_alternative` does not discharge it.
The conclusion's bound is `(sel.rhoThird : ℝ)` with `sel.rhoThird : ℕ`, which
may be `0`; gap 11 says what that costs, and no instance with a nonzero
`rhoThird` is built anywhere in this development. -/
theorem vac_udConnectionBound_of_opt1Run (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) {fin : Opt1State M}
    (hreach : M.Opt1Reaches C (opt1Start C) fin)
    (hinv : M.Opt1Invariant C fin) (hs : fin.stage = .finished)
    (hforestU : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (hforestY : M.IsForestIn C.hbond C.Ycomp)
    (hforestD : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (huniqY : M.ForestUnionUniqueAttachment C.hbond
      (fin.remaining ∩ C.Ycomp)
      (fin.remaining ∩ C.refinement.atomsAtThin C.zetaU))
    (huniqA : M.ForestUnionUniqueAttachment C.hbond
      (C.addedPart fin.remaining)
      (fin.remaining ∩ C.refinement.atomsAtThin C.zetaU ∪
        fin.remaining ∩ C.Ycomp))
    (haffU : usvUpCrossingAffected M C fin.remaining)
    {gamma : ℕ} {K : LayerSelectionConstants}
    (halt : (opt1UDMolecule M htop hbottom hgeom hinv
      (opt1_monoInvariant_of_reaches M hpath hacyclic hreg htop hbottom hgeom
        hreach hinit) hs hforestU hforestY hforestD huniqY
      huniqA).DownComponentAlternative)
    (sel : Definition1212 C.layers C.hbond C.refinement gamma K)
    (hK : C1215Constants C.layers.bounds gamma K)
    (hzD : sel.zetaD = some C.zetaD)
    (hRemark : c1215Remark105 M
      (C.refinement.atomsThinIcc C.zetaD sel.upper.zetaZero))
    (hZU : sel.upper.zetaZero.Lt C.zetaU)
    (hYuniq : tc15YMeetsUniqueLine M C.Ycomp sel.upper.lineSet)
    (hcross : ∀ p ∈ c1215S3 sel.upper C.zetaD,
      vacLineCrossesToUp M C.hbond C.refinement C.zetaD C.zetaU p) :
    (opt1UDMolecule M htop hbottom hgeom hinv
      (opt1_monoInvariant_of_reaches M hpath hacyclic hreg htop hbottom hgeom
        hreach hinit) hs hforestU hforestY hforestD huniqY
      huniqA).UDConnectionBound (sel.rhoThird : ℝ) :=
  vac_udConnectionBound_of_opt1Reaches hpath hacyclic hreg htop hbottom hgeom
    hinit hreach haffU halt
    (tc15_opt1UDMolecule_up M htop hbottom hgeom hinv _ hs hforestU hforestY
      hforestD huniqY huniqA)
    (tc15_opt1UDMolecule_down M htop hbottom hgeom hinv _ hs hforestU
      hforestY hforestD huniqY huniqA)
    sel hK hzD hRemark hZU hYuniq hcross

end RawIncidence

end Boltzmann.Molecule
