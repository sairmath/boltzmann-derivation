module

public import Boltzmann.Molecule.Cutting.BondCountBridge
public import Boltzmann.Molecule.Cutting.RefinedLayers
public import Boltzmann.Molecule.Cutting.Section122

/-!
# A maximal ov-segment lies inside one bond component

Locked source: arXiv:2408.07818v3.

QUOTATION CONVENTION.  Every quotation below, block or inline, is verbatim
from the printed page named with it, under two typographical renderings: the
paper's prime `n′` is written `n'`, and mathematics is set in backticks.
Anything that paraphrases or transcribes rather than quotes says so on the
spot and carries no quotation marks.

Definition 3.1(4), printed page 26:

> "Ov-segments.  For later use, we also define an ov-segment to be a path
> between two atoms (or ends) such that all intermediate atoms in this path
> are O-atoms (except the possible endpoints), and this path is contained in
> a single particle line.  We say an ov-segment is maximal if it is not
> contained in other ov-segments. ... Note that each edge in `M` belongs to a
> unique maximal ov-segment.  Also each bond in `M` is a special case of
> ov-segment (not necessarily maximal)."

Definition 8.4(2), printed page 69:

> "Ov-connectedness.  For a subset `A ⊆ M`, we say it is ov-connected if for
> any two atoms `n, n' ∈ A` there exist atoms `nj ∈ M` (`0 ≤ j ≤ q`) such
> that `(n0, nq) = (n, n')` and `nj` is ov-adjacent with `nj+1`.  The maximal
> ov-connected subsets of `A` are called ov-components of `A`."

and footnote 10 of the same page, whose first sentence is proved below as
`sat_ovComponent_eq_bondComponent_univ` and whose second sentence marks the
limit of what is true:

> "The ov-components of the whole molecule `M` are the same as the
> components.  However the ov-components of subsets `A ⊆ M` might not be the
> same as its components."

## What is supplied here

`BondCountBridge.lean` proves
`bondNumberWithin h S = stateBondCount S + (bcbSplitBonds h S).card` and kills the
correction term as soon as `S` is a union of maximal ov-segments
(`bcbSegmentSaturated`).  Apart from the whole atom set, which
`bcb_segmentSaturated_univ` already settles, it leaves open which sets are
such a union.  The answer, and the reason footnote 10 is phrased the way it
is, is the following chain.

* A maximal ov-segment is a chain of edges `f_0, ..., f_k` joined by serial
  passages at O-atoms.  An edge of the chain that carries an atom on each of
  its two local sides has at least two ports, so by the arity requirements of
  Definition 3.1 it is a bond, and its two atoms are the parent and the child
  of that bond.  Consecutive atoms of a maximal ov-segment are therefore
  BOND-adjacent, not merely ov-adjacent, and all atoms of one maximal
  ov-segment lie in one bond component: this is
  `sat_segmentAtoms_sameBondComponent`.
* Hence a bond component of the whole molecule is a union of maximal
  ov-segments, `sat_bondComponent_segmentSaturated`.  Together with the
  converse direction -- a bond is the zero-passage case of an ov-segment --
  this gives footnote 10's first sentence itself,
  `sat_ovComponent_eq_bondComponent_univ`: on the whole molecule the
  ov-component of an atom and its bond component are the same finite set.
* ATTRIBUTION NOTE, recorded because an earlier draft of this header got it
  wrong.  The two readings of `#bond` also agree on such a component,
  `sat_bcb_bondCount_eq_bondNumberWithin_component`, but that is NOT what
  footnote 10 says.  The footnote mentions neither bonds nor any count, and
  the paper uses one `#bond` throughout: "`#bond` is the number of bonds
  (initially) in `M`" for identity (12.1), printed page 129, and "where
  `#bond` is the number of bonds in `Q'`" for identity (12.8), printed page
  134.  The split into `RawIncidence.stateBondCount` (segment-intact selection,
  `SigmaCount.lean`) and `RawIncidence.bondNumberWithin` (endpoint
  selection, `Recollision.lean`) is a repository modelling artefact, so
  reconciling the two is a repository obligation and not a printed claim.
* For a general atom set `A` the statement can fail, which is footnote 10's
  second sentence: the ov-components of a subset "might not be the same as
  its components".  The bond components of `A` need not be unions of maximal
  ov-segments.  In prose, and only in prose: take a maximal ov-segment whose
  atoms from low to high are `n-`, two interior O-atoms `o1`, `o2`, and
  `n+`, and cut `n+` away, so that `A` contains `n-`, `o1`, `o2` and not
  `n+`.  The bond component of `A` containing `o1` meets that maximal
  ov-segment without containing it, so it is not `bcbSegmentSaturated`;
  worse, the bond between `o1` and `o2` keeps both of its endpoints inside
  the component while the atom `n+` of its maximal ov-segment is gone, so
  that component is not `bcbSegmentClosed` either, and that bond is counted
  by Definition 3.13's `bondNumberWithin` and not by identity (12.1)'s
  `stateBondCount`.
  `sat_not_segmentSaturated_of_segment_cut` records that obstruction as a
  conditional, `sat_bondCount_lt_bondNumberWithin_of_segment_cut` proves
  that the two `#bond` readings then differ strictly, and
  `sat_componentOfClass_segmentSaturated_iff` shows this is the ONLY
  obstruction: a bond component of `A` is a union of maximal ov-segments
  exactly when every maximal ov-segment meeting it stays inside `A`.  The
  statement asked for is therefore proved for the whole molecule and for
  every `A` that is already a union of maximal ov-segments, and is left
  conditional elsewhere; see gap 1 below.  In particular it must NOT be
  assumed for the `remaining` set of an arbitrary `UpState`, nor for its
  bond components.

## Gaps, recorded and not closed

1. NO COUNTEREXAMPLE MOLECULE IS BUILT.  The `n-`, `o1`, `o2`, `n+` sketch
   above is prose.  Nothing in this module or in the repository exhibits a
   concrete `RawIncidence` that satisfies `BondOrientationWellFormed`,
   `NonemptyEndsHaveOnePort`, `EmptyEndsHaveNoPorts` and the two-top /
   two-bottom valence of Definition 3.1(5a) and realises the hypotheses of
   `sat_not_segmentSaturated_of_segment_cut`.  That theorem is therefore a
   conditional obstruction, not a refutation, and this module claims no more
   than the paper's own "might not be the same".
2. PROPOSITION 12.5, CHOICE 3, IS NOT COVERED.  Printed page 132 defines `Q`
   to be the union of all connected components of the single layer `Mℓ'`
   that contain at least one strongly degenerate primitive pair, and printed
   page 134 opens Choice 3 with

   > "Choice 3: in this choice we will gain from A.  For each component `Q'`
   > of `Q`, we cut it as free using UP."

   So the paper's `Q'` is a connected component of one layer, not of the
   whole molecule.  Definition 3.1(5c), printed page 26, only requires
   "If `n` is a parent of `n'` then we must have `ℓ[n] ≥ ℓ[n']`", so a bond,
   hence a maximal ov-segment, may leave `Mℓ'`; by
   `sat_componentOfClass_segmentSaturated_iff` such a `Q'` need not be
   `bcbSegmentSaturated`, and by
   `sat_bondCount_lt_bondNumberWithin_of_segment_cut` the two `#bond`
   readings can then differ on it.  Nothing below may be read as an
   identity for Choice 3.
3. THE POST-CUT MOLECULE IS NOT MODELLED.  The one reading under which a
   `Q'` is a component of a whole molecule is the post-cut molecule `M1` of
   Definition 8.3(2a), printed page 68, whose bonds are redrawn: "First
   remove every bond in `σ`.  Then, for `1 ≤ j ≤ s − 1`, draw a bond between
   `pj` and `pj+1`."  This repository models cut states as subsets of the
   atoms of the ORIGINAL `M`, with `segmentAtoms`, `SegmentIntact` and
   `stateBondCount` always computed in that original `M`, and nothing here
   relates `M.segmentAtoms` to the maximal ov-segments of `M1`.  Closing
   gap 2 needs that missing bridge.

The atom order of `SegmentOrder.lean` and the comparability of
`SegmentLinear.lean` are not needed: the induction below runs directly on the
generating relation `SameMaximalOvSegment`, so no enumeration of the atoms of
a segment in the linear order of Definition 8.3(2) has to be built, and no
particle-line, acyclicity or regularity certificate is used.  The hypotheses
are only the oriented-bond certificate `BondOrientationWellFormed` and the two
edge-arity clauses `NonemptyEndsHaveOnePort` and `EmptyEndsHaveNoPorts` of
`ArityWellFormed`, which are Definition 3.1(1b) read as "an end has one atom,
an empty end has none".
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## An edge with an atom on each side is a bond -/

/-- **Definition 3.1(1b) read backwards.**  An edge carrying a port on each of
its two local sides has two distinct ports, so it is neither a nonempty end
(one port) nor an empty end (no port): it is a bond.

`TreeCount.lean`'s `edgeForm_eq_bond_of_bottom_top` says the same thing from
the whole of `LinePathWellFormed`; only the two arity clauses are needed. -/
theorem sat_edgeForm_eq_bond (M : RawIncidence)
    (hend : M.NonemptyEndsHaveOnePort) (hempty : M.EmptyEndsHaveNoPorts)
    {e : M.Edge} {p q : M.Port} (hp : M.portEdge p = e)
    (hq : M.portEdge q = e) (hps : M.portSide p = .bottom)
    (hqs : M.portSide q = .top) : M.edgeForm e = .bond := by
  classical
  have hne : p ≠ q := by
    intro hEq
    rw [hEq, hqs] at hps
    exact Side.noConfusion hps
  have hmp : p ∈ M.portsOfEdge e := (M.mem_portsOfEdge e p).mpr hp
  have hmq : q ∈ M.portsOfEdge e := (M.mem_portsOfEdge e q).mpr hq
  have hcard : 1 < (M.portsOfEdge e).card :=
    Finset.one_lt_card.mpr ⟨p, hmp, q, hmq, hne⟩
  cases hform : M.edgeForm e with
  | bond => rfl
  | nonemptyEnd status =>
      have hone := hend e status hform
      omega
  | emptyEnd =>
      have hzero := hempty e hform
      omega

/-- Two ports of one edge on the same local side are the same port.  For a
bond this is the oriented-bond certificate, for an end it is the arity
requirement. -/
theorem sat_port_eq_of_portEdge_eq (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {p q : M.Port}
    (hedge : M.portEdge p = M.portEdge q)
    (hside : M.portSide p = M.portSide q) : p = q := by
  classical
  have hmp : p ∈ M.portsOfEdge (M.portEdge p) :=
    (M.mem_portsOfEdge _ p).mpr rfl
  have hmq : q ∈ M.portsOfEdge (M.portEdge p) :=
    (M.mem_portsOfEdge _ q).mpr hedge.symm
  cases hform : M.edgeForm (M.portEdge p) with
  | bond =>
      have hcard : ∀ side : Side,
          (M.portsOfEdgeOnSide (M.portEdge p) side).card = 1 := by
        intro side
        cases side with
        | bottom => exact hbond.bottomPort_card _ hform
        | top => exact hbond.topPort_card _ hform
      refine Finset.card_le_one.mp (le_of_eq (hcard (M.portSide p))) p ?_ q ?_
      · exact (M.mem_portsOfEdgeOnSide _ _ p).mpr ⟨rfl, rfl⟩
      · exact (M.mem_portsOfEdgeOnSide _ _ q).mpr ⟨hedge.symm, hside.symm⟩
  | nonemptyEnd status =>
      exact Finset.card_le_one.mp (le_of_eq (hend _ status hform)) p hmp q hmq
  | emptyEnd =>
      rw [M.portsOfEdge_eq_empty_of_emptyEnd hempty hform] at hmp
      exact absurd hmp (Finset.notMem_empty p)

/-- The two atoms carrying one edge on opposite local sides are the parent and
the child of a bond, hence bond-adjacent in the sense of Definition 3.13. -/
theorem sat_bondAdjacent_of_ports (M : RawIncidence)
    (hend : M.NonemptyEndsHaveOnePort) (hempty : M.EmptyEndsHaveNoPorts)
    {p q : M.Port} (hedge : M.portEdge p = M.portEdge q)
    (hps : M.portSide p = .bottom) (hqs : M.portSide q = .top) :
    M.BondAdjacent (M.portAtom p) (M.portAtom q) :=
  Or.inl ⟨M.portEdge p,
    M.sat_edgeForm_eq_bond hend hempty rfl hedge.symm hps hqs,
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hps, rfl⟩,
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hqs, hedge.symm⟩⟩

/-! ## Bond connectivity without the subtype bookkeeping -/

/-- Two atoms of `S` that lie in one bond component of `S`.  This is
`SameBondComponentWithin` with the two membership certificates carried inside,
so that the relation can be composed without naming them. -/
def satBondLinked (M : RawIncidence) (S : Finset M.Atom) (a b : M.Atom) :
    Prop :=
  ∃ ha : a ∈ S, ∃ hb : b ∈ S, M.SameBondComponentWithin S ⟨a, ha⟩ ⟨b, hb⟩

/-- Every atom of `S` is linked to itself. -/
theorem sat_bondLinked_refl (M : RawIncidence) {S : Finset M.Atom}
    {a : M.Atom} (ha : a ∈ S) : M.satBondLinked S a a :=
  ⟨ha, ha, Relation.EqvGen.refl _⟩

/-- Being linked inside `S` is symmetric. -/
theorem sat_bondLinked_symm (M : RawIncidence) {S : Finset M.Atom}
    {a b : M.Atom} (h : M.satBondLinked S a b) : M.satBondLinked S b a := by
  obtain ⟨ha, hb, hlink⟩ := h
  exact ⟨hb, ha, Relation.EqvGen.symm _ _ hlink⟩

/-- Being linked inside `S` is transitive. -/
theorem sat_bondLinked_trans (M : RawIncidence) {S : Finset M.Atom}
    {a b c : M.Atom} (hab : M.satBondLinked S a b)
    (hbc : M.satBondLinked S b c) : M.satBondLinked S a c := by
  obtain ⟨ha, _, hab'⟩ := hab
  obtain ⟨_, hc, hbc'⟩ := hbc
  exact ⟨ha, hc, Relation.EqvGen.trans _ _ _ hab' hbc'⟩

/-- One bond inside `S` links its two endpoints. -/
theorem sat_bondLinked_of_bondAdjacent (M : RawIncidence)
    {S : Finset M.Atom} {a b : M.Atom} (ha : a ∈ S) (hb : b ∈ S)
    (hadj : M.BondAdjacent a b) : M.satBondLinked S a b :=
  ⟨ha, hb, Relation.EqvGen.rel _ _ hadj⟩

/-- **The one-edge case.**  Two atoms carrying the same edge are linked inside
any `S` containing them: on opposite sides the edge is a bond joining them, on
the same side they are the same atom. -/
theorem sat_bondLinked_of_portEdge_eq (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {S : Finset M.Atom} {p q : M.Port}
    (hedge : M.portEdge p = M.portEdge q) (hp : M.portAtom p ∈ S)
    (hq : M.portAtom q ∈ S) :
    M.satBondLinked S (M.portAtom p) (M.portAtom q) := by
  cases hps : M.portSide p with
  | bottom =>
      cases hqs : M.portSide q with
      | bottom =>
          have hEq : p = q := M.sat_port_eq_of_portEdge_eq hbond hend hempty
            hedge (by rw [hps, hqs])
          rw [hEq]
          exact M.sat_bondLinked_refl hq
      | top =>
          exact M.sat_bondLinked_of_bondAdjacent hp hq
            (M.sat_bondAdjacent_of_ports hend hempty hedge hps hqs)
  | top =>
      cases hqs : M.portSide q with
      | bottom =>
          exact M.sat_bondLinked_symm
            (M.sat_bondLinked_of_bondAdjacent hq hp
              (M.sat_bondAdjacent_of_ports hend hempty hedge.symm hqs hps))
      | top =>
          have hEq : p = q := M.sat_port_eq_of_portEdge_eq hbond hend hempty
            hedge (by rw [hps, hqs])
          rw [hEq]
          exact M.sat_bondLinked_refl hq

/-! ## The serial passages of a maximal ov-segment -/

/-- **The serial step, as a shared atom.**  One unoriented O-serial step
between two edges produces an atom carrying a port on each of them.  In the
source that shared atom is an O-atom, but the statement below keeps no
`atomKind` certificate for it and no record of the orientation of the step:
neither is used by the connectivity argument. -/
theorem sat_exists_ports_of_oSerialAdjacent (M : RawIncidence)
    {lower upper : M.Edge} (h : M.OSerialAdjacent lower upper) :
    ∃ r s : M.Port,
      M.portEdge r = lower ∧ M.portEdge s = upper ∧
        M.portAtom r = M.portAtom s := by
  rcases h with ⟨_, _, hser⟩ | ⟨_, _, hser⟩
  · obtain ⟨r, hra, _, hre⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hser.1
    obtain ⟨s, hsa, _, hse⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hser.2.1
    exact ⟨r, s, hre, hse, hra.trans hsa.symm⟩
  · obtain ⟨r, hra, _, hre⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hser.1
    obtain ⟨s, hsa, _, hse⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hser.2.1
    exact ⟨s, r, hse, hre, hsa.trans hra.symm⟩

/-- **The induction along the segment.**  Fix a maximal ov-segment through the
edge `e` and assume all of its atoms survive in `S`.  Then the atom of a port
on any edge of the segment is linked, inside `S`, to the atom of the fixed
port `p`.  Each step of `SameMaximalOvSegment` contributes the shared atom of
the step -- an O-atom in the source, though no `atomKind` certificate is used
-- which carries a port on each of the two edges of the step. -/
theorem sat_bondLinked_of_sameMaximalOvSegment (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {S : Finset M.Atom} {e : M.Edge}
    (hsub : M.segmentAtoms e ⊆ S) {p : M.Port}
    (hp : M.SameMaximalOvSegment e (M.portEdge p)) {f : M.Edge}
    (hf : M.SameMaximalOvSegment (M.portEdge p) f) :
    ∀ q : M.Port, M.portEdge q = f →
      M.satBondLinked S (M.portAtom p) (M.portAtom q) := by
  induction hf with
  | refl =>
      intro q hq
      have hqseg : M.SameMaximalOvSegment e (M.portEdge q) := by
        rw [hq]; exact hp
      exact M.sat_bondLinked_of_portEdge_eq hbond hend hempty hq.symm
        (hsub (M.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment hp))
        (hsub (M.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment hqseg))
  | tail hprefix hstep ih =>
      intro q hq
      obtain ⟨r, s, hr, hs, hrs⟩ := M.sat_exists_ports_of_oSerialAdjacent hstep
      have hupper : M.SameMaximalOvSegment e (M.portEdge s) := by
        rw [hs]
        exact M.sameMaximalOvSegment_trans hp
          (Relation.ReflTransGen.tail hprefix hstep)
      have hqseg : M.SameMaximalOvSegment e (M.portEdge q) := by
        rw [hq]
        exact M.sameMaximalOvSegment_trans hp
          (Relation.ReflTransGen.tail hprefix hstep)
      have hlow : M.satBondLinked S (M.portAtom p) (M.portAtom r) := ih r hr
      have hhigh : M.satBondLinked S (M.portAtom s) (M.portAtom q) :=
        M.sat_bondLinked_of_portEdge_eq hbond hend hempty (by rw [hs, hq])
          (hsub (M.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment hupper))
          (hsub (M.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment hqseg))
      rw [hrs] at hlow
      exact M.sat_bondLinked_trans hlow hhigh

/-! ## Deliverable 1: one maximal ov-segment, one bond component -/

/-- **All atoms of a maximal ov-segment are linked inside any set containing
them.**  Unpacked form of `sat_segmentAtoms_sameBondComponent`. -/
theorem sat_segmentAtoms_satBondLinked (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {S : Finset M.Atom} {e : M.Edge}
    (hsub : M.segmentAtoms e ⊆ S) {a b : M.Atom}
    (ha : a ∈ M.segmentAtoms e) (hb : b ∈ M.segmentAtoms e) :
    M.satBondLinked S a b := by
  obtain ⟨p, hpa, hps⟩ := (M.mem_segmentAtoms e a).mp ha
  obtain ⟨q, hqb, hqs⟩ := (M.mem_segmentAtoms e b).mp hb
  have hlink : M.satBondLinked S (M.portAtom p) (M.portAtom q) :=
    M.sat_bondLinked_of_sameMaximalOvSegment hbond hend hempty hsub hps
      (M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm hps) hqs)
      q rfl
  rw [hpa, hqb] at hlink
  exact hlink

/-- **Deliverable 1.**  ANY two atoms of one maximal ov-segment lie in the
same bond component of any atom set containing that segment; the statement
quantifies over arbitrary pairs, not only over neighbours.  The proof walks
the segment, where CONSECUTIVE atoms are joined by the bond between them, so
Definition 8.4(1)'s ov-adjacency along a maximal ov-segment is refined by
Definition 3.13's bond connectivity, provided no atom of the segment has been
cut away. -/
theorem sat_segmentAtoms_sameBondComponent (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {S : Finset M.Atom} {e : M.Edge}
    (hsub : M.segmentAtoms e ⊆ S) {a b : M.Atom}
    (ha : a ∈ M.segmentAtoms e) (hb : b ∈ M.segmentAtoms e) :
    M.SameBondComponentWithin S ⟨a, hsub ha⟩ ⟨b, hsub hb⟩ := by
  obtain ⟨_, _, hlink⟩ :=
    M.sat_segmentAtoms_satBondLinked hbond hend hempty hsub ha hb
  exact hlink

/-! ## Footnote 10, first sentence: ov-components of `M` are its components -/

/-- **One ov-parenthood step is a bond link.**  Definition 8.4(1), printed
page 69: the bottom edge at the ov-parent and the top edge at the ov-child
lie in one maximal ov-segment, so both atoms belong to that segment's atom
set and Deliverable 1 links them inside the whole molecule. -/
theorem sat_satBondLinked_univ_of_ovParent (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {parent child : M.Atom}
    (h : M.OvParent parent child) :
    M.satBondLinked (Finset.univ : Finset M.Atom) parent child := by
  obtain ⟨upper, lower, hupper, hlower, hseg⟩ :=
    M.sameMaximalOvSegment_of_ovParent h
  obtain ⟨p, hpa, _, hpe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hupper
  obtain ⟨q, hqa, _, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hlower
  have hp : parent ∈ M.segmentAtoms lower := by
    rw [← hpa]
    exact M.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment
      (by rw [hpe]; exact hseg)
  have hq : child ∈ M.segmentAtoms lower := by
    rw [← hqa]
    exact M.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment
      (by rw [hqe]; exact M.sameMaximalOvSegment_refl lower)
  exact M.sat_segmentAtoms_satBondLinked hbond hend hempty
    (Finset.subset_univ _) hp hq

/-- Definition 8.4(1): ov-adjacent atoms are bond-linked in the whole
molecule. -/
theorem sat_satBondLinked_univ_of_ovAdjacent (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {a b : M.Atom}
    (h : M.OvAdjacent a b) :
    M.satBondLinked (Finset.univ : Finset M.Atom) a b := by
  rcases h with hpar | hpar
  · exact M.sat_satBondLinked_univ_of_ovParent hbond hend hempty hpar
  · exact M.sat_bondLinked_symm
      (M.sat_satBondLinked_univ_of_ovParent hbond hend hempty hpar)

/-- Definition 8.4(2): a chain of ov-adjacency steps through the whole
molecule keeps its two ends in one bond component of the whole molecule. -/
theorem sat_satBondLinked_univ_of_ovConnected (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {a b : M.Atom}
    (h : M.OvConnected a b) :
    M.satBondLinked (Finset.univ : Finset M.Atom) a b := by
  induction h with
  | refl => exact M.sat_bondLinked_refl (Finset.mem_univ a)
  | tail _ hstep ih =>
      exact M.sat_bondLinked_trans ih
        (M.sat_satBondLinked_univ_of_ovAdjacent hbond hend hempty hstep)

/-- The converse direction, and it needs no hypothesis: Definition 3.1(4)
makes each bond a special case of an ov-segment, so bond connectivity inside
any atom set implies ambient ov-connectedness. -/
theorem sat_ovConnected_of_sameBondComponentWithin (M : RawIncidence)
    {A : Finset M.Atom} {x y : M.AtomIn A}
    (h : M.SameBondComponentWithin A x y) : M.OvConnected x.1 y.1 := by
  induction h with
  | rel u v huv =>
      exact M.ovConnected_of_ovAdjacent (M.ovAdjacent_of_bondAdjacent huv)
  | refl u => exact M.ovConnected_refl u.1
  | symm _ _ _ ih => exact M.ovConnected_symm ih
  | trans _ _ _ _ _ ihleft ihright =>
      exact M.ovConnected_trans ihleft ihright

/-- **Footnote 10's first sentence, as a relation.**  On the whole molecule
Definition 8.4(2)'s ov-connectedness and Definition 3.13's bond connectivity
are the same relation on atoms. -/
theorem sat_ovConnected_iff_sameBondComponent_univ (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) (a b : M.Atom) :
    M.OvConnected a b ↔
      M.SameBondComponentWithin (Finset.univ : Finset M.Atom)
        ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ := by
  constructor
  · intro h
    obtain ⟨_, _, hlink⟩ :=
      M.sat_satBondLinked_univ_of_ovConnected hbond hend hempty h
    exact hlink
  · intro h
    exact M.sat_ovConnected_of_sameBondComponentWithin h

/-- **Footnote 10's first sentence, printed page 69:** "The ov-components of
the whole molecule `M` are the same as the components."  The ov-component of
`Finset.univ` around an atom, Definition 8.4(2), and the bond component of
that atom, Definition 3.13, are the same finite set of atoms.  Both sides are
presented through an anchor atom, which is how this repository names the
maximal ov-connected subsets of Definition 8.4(2) (`ovComponentOf`, maximal
by `mem_ovComponentOf_of_ovConnected`) and the components of Definition 3.13
(`componentOfAtomIn`).

Only the three certificates carried throughout this module are used.  The
same traffic between ov-connectedness and bond connectivity is run in
`TreeCount.lean` through `bondGraph`, but from `LinePathWellFormed`, which
bundles these three certificates together with the line-endpoint and
oriented-path data; the hypotheses here are therefore strictly weaker. -/
theorem sat_ovComponent_eq_bondComponent_univ (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) (anchor : M.Atom) :
    M.ovComponentOf (Finset.univ : Finset M.Atom) anchor =
      M.componentOfAtomIn (Finset.univ : Finset M.Atom)
        ⟨anchor, Finset.mem_univ anchor⟩ := by
  classical
  ext b
  rw [M.mem_ovComponentOf, M.mem_componentOfAtomIn]
  constructor
  · rintro ⟨-, hconn⟩
    exact ⟨Finset.mem_univ b,
      (M.sat_ovConnected_iff_sameBondComponent_univ hbond hend hempty b
        anchor).mp (M.ovConnected_symm hconn)⟩
  · rintro ⟨_, hsame⟩
    exact ⟨Finset.mem_univ b, M.ovConnected_symm
      ((M.sat_ovConnected_iff_sameBondComponent_univ hbond hend hempty b
        anchor).mpr hsame)⟩

/-! ## Deliverable 2: bond components are unions of maximal ov-segments -/

/-- **Exactly when a bond component of `A` is a union of maximal
ov-segments.**  The only obstruction is a maximal ov-segment that meets the
component and leaves `A`.

ATTRIBUTION.  This equivalence is not printed anywhere.  Footnote 10 is two
declarative sentences about ov-components versus components, not an
equivalence; what stands below is the sharp form of the mechanism its second
sentence reports, and the condition on the right is the weakest sufficient
one. -/
theorem sat_componentOfClass_segmentSaturated_iff (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) (A : Finset M.Atom)
    (c : M.BondComponent A) :
    M.bcbSegmentSaturated (M.componentOfClass A c) ↔
      ∀ e : M.Edge, ∀ a ∈ M.segmentAtoms e,
        a ∈ M.componentOfClass A c → M.segmentAtoms e ⊆ A := by
  constructor
  · intro hsat e a hae haC x hx
    exact M.componentOfClass_subset A c (hsat e a hae haC hx)
  · intro hall e a hae haC b hbe
    have hsubA : M.segmentAtoms e ⊆ A := hall e a hae haC
    obtain ⟨haA, hac⟩ := (M.mem_componentOfClass A c a).mp haC
    have hlink := M.sat_segmentAtoms_sameBondComponent hbond hend hempty
      hsubA hbe hae
    refine (M.mem_componentOfClass A c b).mpr ⟨hsubA hbe, ?_⟩
    have hmk : M.atomBondComponent A ⟨b, hsubA hbe⟩ =
        M.atomBondComponent A ⟨a, haA⟩ :=
      (M.bondComponentMk_eq_iff A ⟨b, hsubA hbe⟩ ⟨a, haA⟩).mpr hlink
    exact hmk.trans hac

/-- A bond component of a set that is already a union of maximal ov-segments
is itself a union of maximal ov-segments. -/
theorem sat_componentOfClass_segmentSaturated_of_saturated (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {A : Finset M.Atom}
    (hA : M.bcbSegmentSaturated A) (c : M.BondComponent A) :
    M.bcbSegmentSaturated (M.componentOfClass A c) := by
  refine (M.sat_componentOfClass_segmentSaturated_iff hbond hend hempty A
    c).mpr ?_
  intro e a hae haC
  exact hA e a hae (M.componentOfClass_subset A c haC)

/-- **Deliverable 2.**  A bond component of the whole molecule is closed under
maximal ov-segments: it satisfies `bcbSegmentSaturated`.  This is the
ingredient footnote 10's first sentence needs, not that sentence; the
sentence itself is `sat_ovComponent_eq_bondComponent_univ` below. -/
theorem sat_bondComponent_segmentSaturated (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts)
    (c : M.BondComponent (Finset.univ : Finset M.Atom)) :
    M.bcbSegmentSaturated (M.componentOfClass Finset.univ c) :=
  M.sat_componentOfClass_segmentSaturated_of_saturated hbond hend hempty
    (M.bcb_segmentSaturated_univ) c

/-- A bond component of a union of maximal ov-segments satisfies the side
condition of `BondCountBridge.lean`. -/
theorem sat_componentOfClass_segmentClosed_of_saturated (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {A : Finset M.Atom}
    (hA : M.bcbSegmentSaturated A) (c : M.BondComponent A) :
    M.bcbSegmentClosed hbond (M.componentOfClass A c) :=
  M.bcb_segmentClosed_of_segmentSaturated hbond
    (M.sat_componentOfClass_segmentSaturated_of_saturated hbond hend hempty
      hA c)

/-- **Deliverable 2, second half.**  A bond component of the whole molecule
satisfies `bcbSegmentClosed`, so `BondCountBridge.lean` applies to it. -/
theorem sat_bondComponent_segmentClosed (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts)
    (c : M.BondComponent (Finset.univ : Finset M.Atom)) :
    M.bcbSegmentClosed hbond (M.componentOfClass Finset.univ c) :=
  M.bcb_segmentClosed_of_segmentSaturated hbond
    (M.sat_bondComponent_segmentSaturated hbond hend hempty c)

/-! ## Deliverable 3: the two `#bond` counts agree on such a component -/

/-- The two readings of `#bond` agree on a bond component of any set that is
already a union of maximal ov-segments. -/
theorem sat_bcb_bondCount_eq_bondNumberWithin_of_saturated (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts) {A : Finset M.Atom}
    (hA : M.bcbSegmentSaturated A) (c : M.BondComponent A) :
    M.stateBondCount (M.componentOfClass A c) =
      M.bondNumberWithin hbond (M.componentOfClass A c) :=
  M.bcb_bondCount_eq_bondNumberWithin hbond
    (M.sat_componentOfClass_segmentClosed_of_saturated hbond hend hempty hA c)

/-- **Deliverable 3.**  On a bond component of the whole molecule, identity
(12.1)'s `#bond` of `SigmaCount.lean` and Definition 3.13's `#bond` of
`Recollision.lean` are the same number, so the two may be used in one
argument there.  The paper prints a single `#bond`; this agreement is a
repository obligation, and no printed sentence is claimed for it. -/
theorem sat_bcb_bondCount_eq_bondNumberWithin_component (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts)
    (c : M.BondComponent (Finset.univ : Finset M.Atom)) :
    M.stateBondCount (M.componentOfClass Finset.univ c) =
      M.bondNumberWithin hbond (M.componentOfClass Finset.univ c) :=
  M.bcb_bondCount_eq_bondNumberWithin hbond
    (M.sat_bondComponent_segmentClosed hbond hend hempty c)

/-! ## The chain from (12.8) to (12.9) on a component -/

/-- **(12.8) meets (12.9) on one component.**  Display (12.9), printed page
134, transcribed with its sum ranges written inline and not quoted verbatim,
reads `σinit = |Q'| − #bond = Σ_{j=1}^q (1 − ρ(Q_j)) − (q − 1)
= 1 − Σ_{j=1}^q ρ(Q_j)`.

On a bond component of a union of maximal ov-segments, the quantity
`|Q'| − #bond` computed with identity (12.1)'s `RawIncidence.stateBondCount` is
`1 − ρ(Q')` with `ρ` Definition 3.13's recollision number, which is computed
with `RawIncidence.bondNumberWithin`.  The component number is `1` because a
bond component is bond-connected.  The paper's own `Q'` is NOT covered; see
gap 2 in the module header. -/
theorem sat_card_sub_bondCount_eq_one_sub_recollisionNumber_of_saturated
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (hend : M.NonemptyEndsHaveOnePort) (hempty : M.EmptyEndsHaveNoPorts)
    {A : Finset M.Atom} (hA : M.bcbSegmentSaturated A)
    (c : M.BondComponent A) :
    ((M.componentOfClass A c).card : ℤ) -
        (M.stateBondCount (M.componentOfClass A c) : ℤ) =
      1 - M.recollisionNumber hbond (M.componentOfClass A c) := by
  have hcount := M.sat_bcb_bondCount_eq_bondNumberWithin_of_saturated hbond
    hend hempty hA c
  have hone := M.proposition129_bondComponentNumber_componentOfClass A c
  unfold recollisionNumber
  rw [hcount, hone]
  push_cast
  omega

/-- **(12.8) meets (12.9) on a bond component of the whole molecule.**  The
whole-molecule instance of the previous theorem: on `Finset.univ` every
maximal ov-segment is intact, so the two `#bond` readings coincide on every
bond component.

ATTRIBUTION.  This is NOT the object of Choice 3 on printed page 134.  There
`Q'` is a connected component of `Q`, and `Q` is a union of connected
components of the single layer `Mℓ'`, so `Q'` is exactly one of the general
atom sets for which the identification can fail; see gap 2 in the module
header.  No claim is made here about Proposition 12.5. -/
theorem sat_card_sub_bondCount_eq_one_sub_recollisionNumber (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hend : M.NonemptyEndsHaveOnePort)
    (hempty : M.EmptyEndsHaveNoPorts)
    (c : M.BondComponent (Finset.univ : Finset M.Atom)) :
    ((M.componentOfClass Finset.univ c).card : ℤ) -
        (M.stateBondCount (M.componentOfClass Finset.univ c) : ℤ) =
      1 - M.recollisionNumber hbond (M.componentOfClass Finset.univ c) :=
  M.sat_card_sub_bondCount_eq_one_sub_recollisionNumber_of_saturated hbond
    hend hempty (M.bcb_segmentSaturated_univ) c

/-! ## Deliverable 4: where the identification can fail, and why -/

/-- **The obstruction, stated as a conditional.**  If a maximal ov-segment
meets a bond component of `A` while one of its atoms has been cut away from
`A`, then that component is NOT a union of maximal ov-segments.  This is the
mechanism behind the second sentence of footnote 10, printed page 69: the
ov-components of a subset `A` "might not be the same as its components".  No
hypothesis short of saturation repairs this: by
`sat_componentOfClass_segmentSaturated_iff` the saturation of `A` used in the
theorems above is necessary as well as sufficient.

ATTRIBUTION.  Nothing here exhibits a molecule satisfying the hypotheses, so
this is an obstruction and not a refutation; see gap 1 in the module
header. -/
theorem sat_not_segmentSaturated_of_segment_cut (M : RawIncidence)
    {A : Finset M.Atom} (c : M.BondComponent A) {e : M.Edge} {a b : M.Atom}
    (ha : a ∈ M.segmentAtoms e) (haC : a ∈ M.componentOfClass A c)
    (hb : b ∈ M.segmentAtoms e) (hbA : b ∉ A) :
    ¬ M.bcbSegmentSaturated (M.componentOfClass A c) := fun hsat =>
  hbA (M.componentOfClass_subset A c (hsat e a ha haC hb))

/-- **The correction term is genuinely occupied when a segment is cut.**  A
bond keeping both of its endpoints in `S` while its maximal ov-segment loses
an atom belongs to `BondCountBridge.lean`'s correction term. -/
theorem sat_mem_splitBonds_of_segment_cut (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    {bond : M.BondEdge} (hparent : hbond.parentAtom bond ∈ S)
    (hchild : hbond.childAtom bond ∈ S) {x : M.Atom}
    (hx : x ∈ M.segmentAtoms bond.1) (hxS : x ∉ S) :
    bond ∈ M.bcbSplitBonds hbond S :=
  (M.bcb_mem_splitBonds_iff hbond S bond).mpr ⟨⟨hparent, hchild⟩, x, hx, hxS⟩

/-- **The two `#bond` readings then differ strictly.**  This is the precise
sense in which the identification fails on a set that is not a union of
maximal ov-segments: whenever a bond keeps both endpoints in `S` while its
maximal ov-segment loses an atom, identity (12.1)'s `stateBondCount` is strictly
smaller than Definition 3.13's `bondNumberWithin`, so the two may NOT be used
interchangeably there.  Like `sat_not_segmentSaturated_of_segment_cut` this
is conditional: no molecule satisfying the hypotheses is built here, so it is
an obstruction and not a refutation. -/
theorem sat_bondCount_lt_bondNumberWithin_of_segment_cut (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    {bond : M.BondEdge} (hparent : hbond.parentAtom bond ∈ S)
    (hchild : hbond.childAtom bond ∈ S) {x : M.Atom}
    (hx : x ∈ M.segmentAtoms bond.1) (hxS : x ∉ S) :
    M.stateBondCount S < M.bondNumberWithin hbond S := by
  have hmem := M.sat_mem_splitBonds_of_segment_cut hbond hparent hchild hx hxS
  have hpos : 0 < (M.bcbSplitBonds hbond S).card :=
    Finset.card_pos.mpr ⟨bond, hmem⟩
  have hrel := M.bcb_bondNumberWithin_eq_bondCount_add_card_splitBonds hbond S
  omega

end RawIncidence

end Boltzmann.Molecule
