import Boltzmann.Molecule.Cutting.EntryExit
import Boltzmann.Molecule.Cutting.Option1Run
import Boltzmann.Molecule.Cutting.Prop1215Counting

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

## Page 148, inside the proof of (3b), the same survival step, verbatim

> "This claim then implies that this component within `W` must stay in `M_D`
> instead of being included in `M_U` (see Figure 53)."

## What this file proves

Everything is read off the pieces already in the repository: `EntryExit` for
the first entry and the first exit, `Prop1215Counting` for `|S3| >= 0.8
rho'''`, `UDMolecule` for `M_U`, `M_D`, UD connections and goodness, and
`Option1Run` for the molecule Option 1 leaves behind.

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
* `tc15AttachedTo` is the printed clause (ii) and
  `tc15_exists_attached_crossing` produces it: the entry bond's `M_U`
  endpoint lies in `Y` and its component of `Y` meets `p`.
* `tc15_isConnection_of_crossesAt` turns the printed survival sentences into
  `UDMolecule.IsConnection`, so the entry bond really is a UD connection of
  the molecule that Option 1 leaves behind.
* `tc15_line_eq_of_attachedTo` is the printed "the UD connection obtained
  for different `p` must be different (because each `Y` intersects a unique
  `p`)", and `tc15_card_le_card_udConnections` is the resulting injection
  of `S3` into the set of UD connections.
* `tc15_udConnectionBound_of_entryExitPath` is Proposition 12.15(3c) itself:
  a quarter of `rho'''` bounds the number of UD connections, because eight
  tenths of it bounds the size of `S3`, and every UD connection is good by
  Proposition 12.15(3b).  `tc15_opt1UDMolecule_up` and
  `tc15_opt1UDMolecule_down` identify `M_U` and `M_D` of the UD molecule
  that the execution of Option 1 in `Option1Run` builds with the sets that
  Proposition 12.15(3) defines, so that theorem applies to it verbatim.

## The survival sentences against the execution of Option 1

The last section of this file, whose declarations carry the prefix `srv`,
reads the two printed survival sentences of page 149 off the terminating
execution of Definition 12.14, Option 1, that `Option1Run` builds.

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
  `tc15SegmentSurvives` for the state Option 1 leaves behind, modulo the
  deg-2 remainder `srvSegmentNoDegTwo`.
  `srv_segmentNoDegTwo_of_residual` discharges that remainder everywhere the
  execution can: `srv_degreeIn_eq_four_of_cAtom_Ycomp` at the C-atoms of `Y`,
  which carry no fixed end at all and hence have degree four, and
  `srv_three_le_degreeIn_childAtom` at the `M~_zD` endpoint of the bond,
  which carries the bond on a top port and no fixed end on either bottom
  port.  What is left is `srvSegmentResidualDegTwo`; see gap 2 below.
* `srv_mem_intactBonds` and `srv_two_le_intactBonds` count the surviving
  bonds from the component of the `M~_zD` endpoint to `M~_zU u Y`,
  `srv_downComponentStays_of_fixedPort` settles the component from a single
  fixed end inside it, and `srv_downComponentStays_of_dichotomy` turns the
  printed case split `srvDownComponentDichotomy` into
  `tc15DownComponentStays`.
* `srv_survives_and_stays` states both survival sentences for one execution.

## What is NOT proved here

1. The printed side conditions on the path are hypotheses, collected in
   `tc15EntryExitPath`: that the first atom and the last atom of the path
   lie outside `M~_zD`, and that the path meets `M~_zD`.  The printed reason
   for meeting `M~_zD` is `p /~_z p'` for every thin layer `z > zD`, which
   is the defining clause of `S2`; turning that clause into the
   non-connectivity hypothesis of `tc15_meets_of_not_sameComponent` needs a
   successor thin layer of `zD` inside the printed range `zD < z <= z0` of
   (12.25), which the `ThinLayer` order of Definition 12.8 does not supply
   here.  The printed reason for the last atom lying outside `M~_zD` is that
   the path "in the end reaches `p'` which contains an atom in either
   `M~_(zD:zU)` or `M~_zU`", which selects a particular atom of `p'` that
   the relation `~_zD` does not name.
2. The printed survival step is the pair `tc15SegmentSurvives` ("each
   cutting in Option 1 (ii) cannot break the maximal ov-segment containing
   `e`") and `tc15DownComponentStays` ("this component within `W` must stay
   in `M_D` instead of being included in `M_U`").  Both are now discharged
   from the execution of Option 1 in `Option1Run`, each against ONE named
   remainder; see the `srv` section below and the summary above.  What is
   still not proved:

   (a) `srvSegmentResidualDegTwo`.  The deg-2 loops of Option 1 cut any atom
       of degree two, so nothing in the execution stops one of them from
       cutting an atom of the ov-segment of `e` and breaking it.  The
       printed reason it cannot is "any deg 2 atoms that are subsequently
       cut in Option 1 (ii) must belong to `M~_zD` (resp. `M~_zU`) and must
       be O-atom or have two top (resp. bottom) fixed ends".  Of that,
       `srv_degreeIn_eq_four_of_cAtom_Ycomp` proves the `Y` half (a C-atom
       of `Y` carries no fixed end at all, hence has degree four) and
       `srv_three_le_degreeIn_childAtom` proves it at the `M~_zD` endpoint
       of `e` when that endpoint is a C-atom.  The atoms left over are the
       O-atoms of the segment and its C-atoms in `V` other than that
       endpoint.  At an interior O-atom the OTHER particle line through it
       contributes the other serial pair of ports, and cutting THAT line
       above and below the atom lowers its degree to two without touching
       the ov-segment of `e`; nothing in this development rules that
       configuration out, and the printed sentence does not argue against
       it either, since it allows the cut deg 2 atom to be an O-atom.
   (b) `srvDownComponentDichotomy`, which is the printed sentence "if the
       component `X` is not affected by the cuttings in Option 1 ... then we
       must have `Z1 subset Y` so `e'` is also a UD connection ...; if `X`
       is affected, then the (possibly new) component of `X` containing `n`
       will contain at least one deg 3 atom after Option 1 (cf. Remark
       10.6)" carried verbatim as a hypothesis.  Both of its branches are
       about the EXIT bond `e'`, which gap 3 below explains is not tracked
       here, and its second branch is Remark 10.6, which is not formalized.
       `srv_downComponentStays_of_dichotomy` turns it into
       `tc15DownComponentStays`, and `srv_mem_intactBonds` proves the one
       half that needs no `e'`: the printed "the component `X` has at least
       one bond connecting to `M~_zU u Y`", which is `e` itself.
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
7. Nothing above derives the hypotheses `hup` and `hdown` for a particular
   run of Option 1 beyond the two `rfl` lemmas named in the summary, and no
   module imports this one, so nothing printed is discharged downstream by
   it.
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

/-- **The printed "`e` remains a UD connection after Option 1"**, page 149.

A bond whose parent endpoint lies in `Y` and whose child endpoint lies in
`M~_zD` is a UD connection of the molecule `M_UD` left by Option 1, as soon
as its maximal ov-segment is intact there and its child endpoint was not
swept into `M_U` with a full one-bond component of `M~_zD`.  Those two
provisos are the printed survival sentences; everything else is read off the
definitions of `M_U` and `M_D`. -/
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
    exact Finset.mem_union_left _
      (Finset.mem_inter.mpr ⟨hpstate, Finset.mem_union_right _ hmY⟩)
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
inside `M~_(zD:z0]` - are the hypothesis `hside`. -/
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

/-- **The printed claim of page 148 for one line `p`**: "after Option 1 ...
there exists a UD connection `e` in `M_UD` such that ... (ii) it either
belongs to `p`, or its `M_U` endpoint belongs to a connected component of `Y`
intersecting `p`".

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
    (hseg : tc15SegmentSurvives M hbond Rf zetaD Y state)
    (hstay : tc15DownComponentStays M hbond Rf zetaD zetaU Y state)
    {p : M.Line}
    (hcapture : ∀ a ∈ Rf.atomsThinIoo zetaD zetaU, M.AtomOnLine a p → a ∈ Y)
    (hpath : tc15EntryExitPath M hbond Rf zetaD zetaZero p) :
    ∃ e : M.BondEdge, U.IsConnection e ∧ tc15AttachedTo M hbond Y e p := by
  obtain ⟨head, steps, hwalk, hmem, hhead, hstart, hend, hmeet⟩ := hpath
  obtain ⟨e, hchild, hmY, hattach⟩ :=
    tc15_exists_attached_crossing hbond hZU hcapture hYclosed hparent hwalk
      hmem hhead hstart hend hmeet
  exact ⟨e, tc15_isConnection_of_crossesAt hup hdown hYsub
    (ThinLayer.lt_of_le_of_lt hDZ hZU) hchild hmY (hseg e hmY hchild)
    (hstay e hmY hchild), hattach⟩

/-! ## Proposition 12.15(3c) -/

/-- **Proposition 12.15(3c)**, printed page 147, verbatim:

> "(c) Define the set of UD connections to be the set of bonds connecting an
> atom in `M_U` and an atom in `M_D`.  We say two UD connections are
> connected via `M_D`, if the `M_D` endpoints of them belong to the same
> connected component of `M_D`.  Then, there exist at least `(rho'''/4)` many
> UD connections, such that each UD connection is either connected to another
> UD connection via `M_D`, or has its `M_D` endpoint belonging to component
> of `M_D` that contains a deg 3 atom."

The printed proof is carried out: the bound on the size of `S3` comes from
`Prop1215Counting`, each line of `S3` yields a UD connection attached to it
by the printed first entry construction, the attachment makes the map
injective, and Proposition 12.15(3b) makes every UD connection good. -/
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
    (hseg : tc15SegmentSurvives M hbond Rf zetaD Y state)
    (hstay : tc15DownComponentStays M hbond Rf zetaD zetaU Y state)
    (hpath : ∀ p ∈ c1215S3 sel.upper zetaD,
      tc15EntryExitPath M hbond Rf zetaD sel.upper.zetaZero p) :
    U.UDConnectionBound (sel.rhoThird : ℝ) := by
  have hsub : c1215S3 sel.upper zetaD ⊆ sel.upper.lineSet := fun q hq =>
    c1215S2_subset_lineSet sel.upper zetaD
      (c1215S3_subset_S2 sel.upper zetaD hq)
  refine tc15_udConnectionBound_of_attached halt hsub hYuniq
    (fun q hq => ?_) ?_
  · exact tc15_exists_connection_of_entryExitPath hup hdown hZU
      (sel.zetaD_le zetaD hzD) hYsub hYclosed hparent hseg hstay
      (fun a haIoo hal => hcapture q (hsub hq) a haIoo hal) (hpath q hq)
  · exact tc15_quarter_le_of_eight_tenths
      (c1215card_S3_ge sel hK hzD hRemark)

/-! ## The UD molecule that Option 1 builds -/

/-- The set `M_U` of the UD molecule that the execution of Option 1 in
`Option1Run` leaves behind is the set `M_U` of Proposition 12.15(3), so
`tc15_udConnectionBound_of_entryExitPath` applies to it verbatim. -/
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
maximal ov-segment inside the molecule that Option 1 leaves behind.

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
is read as the printed deg 3 atom in the component of `n`. -/
def srvDownComponentDichotomy (M : RawIncidence) (C : M.Opt1Setup)
    (state : Finset M.Atom) : Prop :=
  ∀ e : M.BondEdge, C.hbond.parentAtom e ∈ C.Ycomp →
    ∀ h : C.hbond.childAtom e ∈ C.downPart state,
      (∃ b ∈ M.componentOfAtomIn (C.downPart state)
          ⟨C.hbond.childAtom e, h⟩, M.degreeIn state b = 3) ∨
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
`srvSegmentNoDegTwo` and the printed case split `srvDownComponentDichotomy`,
each carried as a hypothesis; everything else is read off the execution. -/
theorem srv_survives_and_stays {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (hdeg : srvSegmentNoDegTwo M C) {fin : Opt1State M}
    (hreach : M.Opt1Reaches C (opt1Start C) fin)
    (hdich : srvDownComponentDichotomy M C fin.remaining) :
    tc15SegmentSurvives M C.hbond C.refinement C.zetaD C.Ycomp
        fin.remaining ∧
      tc15DownComponentStays M C.hbond C.refinement C.zetaD C.zetaU C.Ycomp
        fin.remaining :=
  ⟨srv_segmentSurvives_of_reaches hgeom hdeg hreach,
    srv_downComponentStays_of_dichotomy M hdich⟩

end RawIncidence

end Boltzmann.Molecule
