module

public import Boltzmann.Molecule.Cutting.RefinedLayers
public import Boltzmann.Molecule.Cutting.FourCount

/-!
# Remark 10.6: a full component of `M\A` was already a component of `M`

Locked source: arXiv:2408.07818v3, Remark 10.6, printed pages 98--99:

> "Remark 10.6.  The following fact will be convenient to note: suppose we cut
> `A` subset of `M` as free, then this may divide the remaining set `M\A` into
> connected components; however, any full component of `M\A` must also be a
> full component of `M` before cutting `A` as free (in other words, any newly
> created connected component must have at least one fixed end).  This is
> because, when any bond or ov-segment is broken in cutting `A` as free, we get
> a fixed end at every atom in this ov-segment that belongs to `M\A`, see
> Remark 8.6."

The printed reason is Remark 8.6(2), printed page 70:

> "In particular, if we cut `A` as free, then this cutting generates (one or
> more) fixed end at every atom `n` in `M\A` that is ov-adjacent to an atom in
> `A`, and not at any other atom."

## How the remark is read here

A cut state is the surviving atom set of `Cut.lean`, so "before cutting `A` as
free" is a state `S` and "after" is the state `T` with `T` included in `S`;
the cut set is `A = S\T`.  A set of atoms is full in a state when every one of
its atoms has degree four there (`r106IsFullIn`), which by
`degreeIn_add_card_fixedPortsIn` is exactly "the set carries no fixed port".
This is the same notion as `IsFullUpComponent` of `UDMolecule.lean`, and for
the uncut state `Finset.univ` it is Definition 3.2 itself
(`r106_isFullIn_univ_iff_isFull`).

The printed reason is `r106_fixedPortsIn_nonempty_of_segment_broken`: if a
maximal ov-segment is broken in `T`, then EVERY atom of that segment carries a
fixed port in `T`.  At a C-atom this is Definition 8.3(2b) directly; at an
O-atom the segment is entered through some port, and the serial partner of a
top port is a bottom port on the same segment, which carries the fixed half
of the simple pair.  Definition 8.3(2b) prescribes which half of the pair is
fixed and not which port of the O-atom carries it; the side used here is the
canonical choice of `Cut.lean`, and only the existence of the fixed port is
used below.  `r106_newlyFixedPortsAt_nonempty_of_segment_broken` upgrades
this to the printed "we GET a fixed end", using Remark 8.7 to see that the
segment carried no fixed end before the cut.

The conclusion is `r106_componentOfAtomIn_eq_of_isFullIn`: a full component of
`T` is closed under every bond of the ambient molecule
(`r106_mem_of_bondAdjacent_of_isFullIn`), hence coincides with the component
of the same atom in any larger state `S`; and
`r106_isFullIn_of_isFullIn_of_subset` transports fullness back to `S`.  The
parenthetical form is `r106_exists_fixedPort_of_componentOfAtomIn_ne`: a
component of the new state that is not a component of the old one carries at
least one fixed port.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Full sets of atoms in a cut state -/

/-- A set of atoms is full in a cut state when each of its atoms has degree
four there.  Applied to a connected component this is the "full component" of
Remark 10.6, and it is the predicate `IsFullUpComponent` of `UDMolecule.lean`
with the component spelled out. -/
def r106IsFullIn (M : RawIncidence) (S X : Finset M.Atom) : Prop :=
  ∀ a ∈ X, M.degreeIn S a = 4

/-- **Definition 8.1(2) in a cut state.**  An atom has degree four exactly
when it carries no fixed port. -/
theorem r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (S : Finset M.Atom) (a : M.Atom) :
    M.degreeIn S a = 4 ↔ M.fixedPortsIn S a = ∅ := by
  classical
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  constructor
  · intro h4
    rw [← Finset.card_eq_zero]
    omega
  · intro hempty
    rw [hempty] at hsum
    simp only [Finset.card_empty] at hsum
    omega

/-- **Deliverable (1).**  A set of atoms is full in a cut state exactly when
none of its atoms carries a fixed port there. -/
theorem r106_isFullIn_iff_forall_fixedPortsIn_eq_empty (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (S X : Finset M.Atom) :
    M.r106IsFullIn S X ↔ ∀ a ∈ X, M.fixedPortsIn S a = ∅ := by
  unfold r106IsFullIn
  constructor
  · intro h a ha
    exact (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty htop hbottom S
      a).mp (h a ha)
  · intro h a ha
    exact (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty htop hbottom S
      a).mpr (h a ha)

/-- One fixed port already lowers the degree below four. -/
theorem r106_degreeIn_le_three_of_fixedPortsIn_nonempty (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a : M.Atom} (h : (M.fixedPortsIn S a).Nonempty) :
    M.degreeIn S a ≤ 3 := by
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  have hpos : 0 < (M.fixedPortsIn S a).card := Finset.card_pos.mpr h
  omega

/-- A set with a fixed port at one of its atoms is not full. -/
theorem r106_not_isFullIn_of_fixedPortsIn_nonempty (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S X : Finset M.Atom} {a : M.Atom} (ha : a ∈ X)
    (h : (M.fixedPortsIn S a).Nonempty) : ¬ M.r106IsFullIn S X := by
  intro hfull
  have hle := M.r106_degreeIn_le_three_of_fixedPortsIn_nonempty htop hbottom h
  have h4 := hfull a ha
  omega

/-- Definition 3.2 is the uncut case of fullness: the whole molecule is full in
the state `Finset.univ` exactly when it has no fixed end. -/
theorem r106_isFullIn_univ_iff_isFull (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts) :
    M.r106IsFullIn Finset.univ Finset.univ ↔ M.IsFull := by
  rw [← M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom]
  unfold r106IsFullIn
  constructor
  · intro h a
    rw [← M.degreeIn_univ_eq_degree hpath hacyclic a]
    exact h a (Finset.mem_univ a)
  · intro h a _
    rw [M.degreeIn_univ_eq_degree hpath hacyclic a]
    exact h a

/-! ## Remark 8.6: every atom of a broken ov-segment gains a fixed end -/

/-- Every O-atom of a maximal ov-segment carries a BOTTOM port of that
segment.  If the port through which the atom meets the segment is a top port,
its serial partner is a bottom port at the same atom, and serial ports at an
O-atom carry edges of one maximal ov-segment. -/
theorem r106_exists_bottom_port_on_segment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} {b : M.Atom}
    (hO : M.atomKind b = .O) (hb : b ∈ M.segmentAtoms e) :
    ∃ p : M.Port, M.portAtom p = b ∧ M.portSide p = .bottom ∧
      M.SameMaximalOvSegment e (M.portEdge p) := by
  obtain ⟨p, hpatom, hpseg⟩ := (M.mem_segmentAtoms e b).mp hb
  cases hside : M.portSide p with
  | bottom => exact ⟨p, hpatom, hside, hpseg⟩
  | top =>
      obtain ⟨q, hserial⟩ := M.exists_serialPartner hpath p
      have hqatom : M.portAtom q = b := hserial.1.symm.trans hpatom
      have hqside : M.portSide q = .bottom := by
        cases hq : M.portSide q with
        | bottom => rfl
        | top => exact absurd (hside.trans hq.symm) hserial.2.1
      have hO' : M.atomKind (M.portAtom p) = .O := by rw [hpatom]; exact hO
      have hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
        M.sameMaximalOvSegment_of_serialPortsAt hO' hserial
      exact ⟨q, hqatom, hqside, hpseg.trans hsame⟩

/-- **Deliverable (3), the printed reason.**  When a maximal ov-segment is
broken by a cut, every atom of that segment carries a fixed port in the
surviving state: at a C-atom by Definition 8.3(2b) directly, at an O-atom
through the fixed half of the simple pair, which `Cut.lean` draws on the
bottom port.  Definition 8.3(2b) prescribes which half of the pair is fixed
and not which port of the O-atom carries it, so the side is a convention of
the model and only the existence of the fixed port is used.

The printed sentence restricts the fixed end to the atoms of the segment
"that belong to `M\A`"; the statement below drops that restriction, because
in this model every atom of a broken segment carries the port.  For an atom
that was itself cut the port corresponds to nothing in Definition 8.3, whose
clause (2a) gives such an atom a free end, so that case of the statement is
an artefact of the model and is never used.  The printed restriction is
carried explicitly by `r106_newlyFixedPortsAt_nonempty_of_segment_broken`
below, whose `hbT : b in T` is exactly "belongs to `M\A`". -/
theorem r106_exists_fixed_port_of_segment_broken (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {T : Finset M.Atom} {e : M.Edge}
    (hbroken : ¬ M.SegmentIntact T e) {b : M.Atom}
    (hb : b ∈ M.segmentAtoms e) :
    ∃ p : M.Port, M.portAtom p = b ∧
      M.SameMaximalOvSegment e (M.portEdge p) ∧
      M.portForm T p = .nonemptyEnd .fixed := by
  by_cases hC : M.atomKind b = .C
  · obtain ⟨p, hpatom, hpseg⟩ := (M.mem_segmentAtoms e b).mp hb
    have hpbroken : ¬ M.SegmentIntact T (M.portEdge p) := by
      intro hintact
      exact hbroken ((M.segmentIntact_congr T hpseg).mpr hintact)
    have hpC : M.atomKind (M.portAtom p) = .C := by rw [hpatom]; exact hC
    exact ⟨p, hpatom, hpseg, M.portForm_of_broken_cAtom hpbroken hpC⟩
  · have hO : M.atomKind b = .O := by
      cases hkind : M.atomKind b with
      | C => exact absurd hkind hC
      | O => rfl
    obtain ⟨p, hpatom, hpside, hpseg⟩ :=
      M.r106_exists_bottom_port_on_segment hpath hO hb
    have hpbroken : ¬ M.SegmentIntact T (M.portEdge p) := by
      intro hintact
      exact hbroken ((M.segmentIntact_congr T hpseg).mpr hintact)
    have hpO : M.atomKind (M.portAtom p) = .O := by rw [hpatom]; exact hO
    exact ⟨p, hpatom, hpseg,
      M.portForm_of_broken_oAtom_bottom hpbroken hpO hpside⟩

/-- The fixed end of `r106_exists_fixed_port_of_segment_broken`, packaged as
nonemptiness of the fixed ports at the atom. -/
theorem r106_fixedPortsIn_nonempty_of_segment_broken (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {T : Finset M.Atom} {e : M.Edge}
    (hbroken : ¬ M.SegmentIntact T e) {b : M.Atom}
    (hb : b ∈ M.segmentAtoms e) : (M.fixedPortsIn T b).Nonempty := by
  obtain ⟨p, hpatom, _, hpfix⟩ :=
    M.r106_exists_fixed_port_of_segment_broken hpath hbroken hb
  exact ⟨p, (M.mem_fixedPortsIn T b p).mpr ⟨hpatom, hpfix⟩⟩

/-- **Deliverable (3), in the printed tense.**  If a maximal ov-segment was
intact before the cut and is broken by it, then every surviving atom of that
segment GAINS a fixed end: the port supplied above carried no fixed end
before, because by Remark 8.7 an intact segment meeting two distinct atoms
carries none. -/
theorem r106_newlyFixedPortsAt_nonempty_of_segment_broken (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {S T : Finset M.Atom} {e : M.Edge} (hintact : M.SegmentIntact S e)
    (hbroken : ¬ M.SegmentIntact T e) {b : M.Atom}
    (hb : b ∈ M.segmentAtoms e) (hbT : b ∈ T) :
    (M.newlyFixedPortsAt S T b).Nonempty := by
  obtain ⟨x, hx, hxT⟩ := M.exists_removed_atom_of_not_segmentIntact hbroken
  have hxb : x ≠ b := by
    intro hEq
    exact hxT (hEq ▸ hbT)
  obtain ⟨p, hpatom, hpseg, hpfix⟩ :=
    M.r106_exists_fixed_port_of_segment_broken hpath hbroken hb
  refine ⟨p, (M.mem_newlyFixedPortsAt S T b p).mpr ⟨hpatom, ?_, hpfix⟩⟩
  exact M.portForm_ne_fixed_on_segment hpath hreg hintact hx hb hxb hpseg

/-! ## Remark 8.6 through a bond -/

/-- A bond of the ambient molecule puts both of its endpoints on one maximal
ov-segment. -/
theorem r106_mem_segmentAtoms_of_parentVia (M : RawIncidence) {e : M.Edge}
    {x y : M.Atom} (h : M.ParentVia e x y) :
    x ∈ M.segmentAtoms e ∧ y ∈ M.segmentAtoms e := by
  obtain ⟨px, hpxatom, _, hpxedge⟩ :=
    M.exists_port_of_edgeAtAtomOnSide h.2.1
  obtain ⟨py, hpyatom, _, hpyedge⟩ :=
    M.exists_port_of_edgeAtAtomOnSide h.2.2
  constructor
  · refine (M.mem_segmentAtoms e x).mpr ⟨px, hpxatom, ?_⟩
    rw [hpxedge]
    exact M.sameMaximalOvSegment_refl e
  · refine (M.mem_segmentAtoms e y).mpr ⟨py, hpyatom, ?_⟩
    rw [hpyedge]
    exact M.sameMaximalOvSegment_refl e

/-- **Remark 8.6(2) through a bond.**  A surviving atom bonded to a cut atom
carries a fixed port in the surviving state: the bond's own maximal ov-segment
meets the cut atom, hence is broken. -/
theorem r106_fixedPortsIn_nonempty_of_bondAdjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {T : Finset M.Atom} {x y : M.Atom}
    (hadj : M.BondAdjacent x y) (hy : y ∉ T) :
    (M.fixedPortsIn T x).Nonempty := by
  have key : ∀ e : M.Edge, x ∈ M.segmentAtoms e → y ∈ M.segmentAtoms e →
      (M.fixedPortsIn T x).Nonempty := by
    intro e hx hymem
    have hbroken : ¬ M.SegmentIntact T e := by
      intro hintact
      exact hy (hintact hymem)
    exact M.r106_fixedPortsIn_nonempty_of_segment_broken hpath hbroken hx
  rcases hadj with ⟨e, hvia⟩ | ⟨e, hvia⟩
  · obtain ⟨hx, hymem⟩ := M.r106_mem_segmentAtoms_of_parentVia hvia
    exact key e hx hymem
  · obtain ⟨hymem, hx⟩ := M.r106_mem_segmentAtoms_of_parentVia hvia
    exact key e hx hymem

/-- **Every maximal ov-segment meeting a full set is intact.**  A broken
segment would put a fixed port at each of its atoms, and a full set has none.
This is what makes the ambient-bond components of `componentOfAtomIn` the
right reading of "component of `M\A`" for a FULL component: none of the bonds
inside it is destroyed by the cut. -/
theorem r106_segmentIntact_of_isFullIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {T X : Finset M.Atom}
    (hfull : M.r106IsFullIn T X) {x : M.Atom} (hx : x ∈ X) {e : M.Edge}
    (hxe : x ∈ M.segmentAtoms e) : M.SegmentIntact T e := by
  by_contra hbroken
  have hne := M.r106_fixedPortsIn_nonempty_of_segment_broken hpath hbroken hxe
  exact M.r106_not_isFullIn_of_fixedPortsIn_nonempty htop hbottom hx hne hfull

/-- Every bond at an atom of a full set survives the cut: its own maximal
ov-segment is intact. -/
theorem r106_segmentIntact_of_parentVia_of_isFullIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {T X : Finset M.Atom}
    (hfull : M.r106IsFullIn T X) {e : M.Edge} {x y : M.Atom}
    (hvia : M.ParentVia e x y) (hx : x ∈ X) : M.SegmentIntact T e :=
  M.r106_segmentIntact_of_isFullIn hpath htop hbottom hfull hx
    (M.r106_mem_segmentAtoms_of_parentVia hvia).1

/-! ## A full component is closed under the bonds of the ambient molecule -/

/-- One bond inside the selected atom set already joins its two endpoints in
the same component. -/
theorem r106_sameBondComponentWithin_rel (M : RawIncidence)
    {A : Finset M.Atom} (x y : M.AtomIn A)
    (h : M.BondAdjacent x.1 y.1) : M.SameBondComponentWithin A x y := by
  unfold SameBondComponentWithin
  exact Relation.EqvGen.rel x y h

/-- Bond connectivity inside a selected atom set is reflexive. -/
theorem r106_sameBondComponentWithin_refl (M : RawIncidence)
    {A : Finset M.Atom} (x : M.AtomIn A) :
    M.SameBondComponentWithin A x x := by
  unfold SameBondComponentWithin
  exact Relation.EqvGen.refl x

/-- Bond connectivity inside a selected atom set is symmetric. -/
theorem r106_sameBondComponentWithin_symm (M : RawIncidence)
    {A : Finset M.Atom} {x y : M.AtomIn A}
    (h : M.SameBondComponentWithin A x y) :
    M.SameBondComponentWithin A y x := by
  unfold SameBondComponentWithin at h ⊢
  exact Relation.EqvGen.symm x y h

/-- Bond connectivity inside a selected atom set is transitive. -/
theorem r106_sameBondComponentWithin_trans (M : RawIncidence)
    {A : Finset M.Atom} {x y z : M.AtomIn A}
    (hxy : M.SameBondComponentWithin A x y)
    (hyz : M.SameBondComponentWithin A y z) :
    M.SameBondComponentWithin A x z := by
  unfold SameBondComponentWithin at hxy hyz ⊢
  exact Relation.EqvGen.trans x y z hxy hyz

/-- **The heart of Remark 10.6.**  A full component of a cut state absorbs
every atom bonded to it: an atom outside the surviving set would create a
fixed end inside the component by Remark 8.6, and an atom inside the surviving
set lies in the same component by definition. -/
theorem r106_mem_of_bondAdjacent_of_isFullIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {T : Finset M.Atom}
    {a : M.AtomIn T}
    (hfull : M.r106IsFullIn T (M.componentOfAtomIn T a)) {x y : M.Atom}
    (hx : x ∈ M.componentOfAtomIn T a) (hadj : M.BondAdjacent x y) :
    y ∈ M.componentOfAtomIn T a := by
  obtain ⟨hxT, hxsame⟩ := (M.mem_componentOfAtomIn T a x).mp hx
  by_cases hy : y ∈ T
  · refine (M.mem_componentOfAtomIn T a y).mpr ⟨hy, ?_⟩
    have hstep : M.SameBondComponentWithin T ⟨y, hy⟩ ⟨x, hxT⟩ :=
      M.r106_sameBondComponentWithin_rel ⟨y, hy⟩ ⟨x, hxT⟩
        (M.bondAdjacent_symm hadj)
    exact M.r106_sameBondComponentWithin_trans hstep hxsame
  · exfalso
    have hne := M.r106_fixedPortsIn_nonempty_of_bondAdjacent hpath hadj hy
    exact M.r106_not_isFullIn_of_fixedPortsIn_nonempty htop hbottom hx hne
      hfull

/-- Bond connectivity inside a smaller atom set survives in a larger one. -/
theorem r106_sameBondComponentWithin_mono (M : RawIncidence)
    {T S : Finset M.Atom} (hsub : T ⊆ S) {x y : M.AtomIn T}
    (h : M.SameBondComponentWithin T x y) :
    M.SameBondComponentWithin S ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ := by
  induction h with
  | rel u v huv =>
      exact M.r106_sameBondComponentWithin_rel ⟨u.1, hsub u.2⟩
        ⟨v.1, hsub v.2⟩ huv
  | refl u => exact M.r106_sameBondComponentWithin_refl ⟨u.1, hsub u.2⟩
  | symm _ _ _ ih => exact M.r106_sameBondComponentWithin_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ =>
      exact M.r106_sameBondComponentWithin_trans ih₁ ih₂

/-- Membership in a full component is constant along bond connectivity in any
larger state: every one-step move either stays inside the component or leaves
it, and `r106_mem_of_bondAdjacent_of_isFullIn` forbids leaving. -/
theorem r106_mem_iff_of_sameBondComponentWithin (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {T S : Finset M.Atom}
    {a : M.AtomIn T}
    (hfull : M.r106IsFullIn T (M.componentOfAtomIn T a)) {x y : M.AtomIn S}
    (h : M.SameBondComponentWithin S x y) :
    (x.1 ∈ M.componentOfAtomIn T a ↔ y.1 ∈ M.componentOfAtomIn T a) := by
  induction h with
  | rel u v huv =>
      constructor
      · intro hu
        exact M.r106_mem_of_bondAdjacent_of_isFullIn hpath htop hbottom hfull
          hu huv
      · intro hv
        exact M.r106_mem_of_bondAdjacent_of_isFullIn hpath htop hbottom hfull
          hv (M.bondAdjacent_symm huv)
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## The printed conclusion -/

/-- **Remark 10.6, first half.**  A full component of the state after cutting
`A` as free is a component of the state before: the two components of the same
atom coincide. -/
theorem r106_componentOfAtomIn_eq_of_isFullIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {T S : Finset M.Atom}
    (hsub : T ⊆ S) {a : M.AtomIn T}
    (hfull : M.r106IsFullIn T (M.componentOfAtomIn T a)) :
    M.componentOfAtomIn S ⟨a.1, hsub a.2⟩ = M.componentOfAtomIn T a := by
  classical
  have hself : a.1 ∈ M.componentOfAtomIn T a :=
    M.mem_componentOfAtomIn_self T a
  ext c
  constructor
  · intro hc
    obtain ⟨hcS, hcsame⟩ := (M.mem_componentOfAtomIn S _ c).mp hc
    exact (M.r106_mem_iff_of_sameBondComponentWithin hpath htop hbottom hfull
      (x := ⟨c, hcS⟩) (y := ⟨a.1, hsub a.2⟩) hcsame).mpr hself
  · intro hc
    obtain ⟨hcT, hcsame⟩ := (M.mem_componentOfAtomIn T a c).mp hc
    exact (M.mem_componentOfAtomIn S _ c).mpr ⟨hsub hcT,
      M.r106_sameBondComponentWithin_mono hsub hcsame⟩

/-- Cutting never raises the degree of a surviving atom, so a set full after a
cut was already full before it. -/
theorem r106_isFullIn_of_isFullIn_of_subset (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {T S X : Finset M.Atom} (hsub : T ⊆ S) (hXT : X ⊆ T)
    (hfull : M.r106IsFullIn T X) : M.r106IsFullIn S X := by
  intro a ha
  have hlaw :=
    M.degreeIn_add_card_newlyFixedPortsAt hpath hreg hsub (hXT ha)
  have hcap := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  have h4 := hfull a ha
  omega

/-- **Remark 10.6.**  A full component of `M\A` is a full component of `M`
before cutting `A` as free. -/
theorem r106_full_component_of_full_component (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {T S : Finset M.Atom} (hsub : T ⊆ S) {a : M.AtomIn T}
    (hfull : M.r106IsFullIn T (M.componentOfAtomIn T a)) :
    M.componentOfAtomIn S ⟨a.1, hsub a.2⟩ = M.componentOfAtomIn T a ∧
      M.r106IsFullIn S (M.componentOfAtomIn T a) :=
  ⟨M.r106_componentOfAtomIn_eq_of_isFullIn hpath htop hbottom hsub hfull,
    M.r106_isFullIn_of_isFullIn_of_subset hpath hreg htop hbottom hsub
      (M.componentOfAtomIn_subset T a) hfull⟩

/-- **Remark 10.6, parenthetical form.**  A component of the state after the
cut that is NOT a component of the state before it carries at least one fixed
port. -/
theorem r106_exists_fixedPort_of_componentOfAtomIn_ne (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {T S : Finset M.Atom}
    (hsub : T ⊆ S) {a : M.AtomIn T}
    (hne : M.componentOfAtomIn S ⟨a.1, hsub a.2⟩ ≠
      M.componentOfAtomIn T a) :
    ∃ b ∈ M.componentOfAtomIn T a, (M.fixedPortsIn T b).Nonempty := by
  classical
  by_contra hcontra
  refine hne (M.r106_componentOfAtomIn_eq_of_isFullIn hpath htop hbottom hsub
    ?_)
  intro b hb
  refine (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty htop hbottom T
    b).mpr ?_
  rw [← Finset.not_nonempty_iff_eq_empty]
  intro hnonempty
  exact hcontra ⟨b, hb, hnonempty⟩

/-- **Remark 10.6 for one affected component.**  A component one of whose
atoms is bonded to an atom outside the cut state carries a fixed port there,
hence is not full.  The carrier `A` and the cut state `T` are unrelated in
the statement: membership is read in `A` and degrees are read in `T`, which is
how the component of an endpoint inside one thin layer is taken while degrees
are read in the whole state.  This is the form that the printed "if `X` is
affected, then the (possibly new) component of `X` containing `n` will contain
at least one deg 3 atom after Option 1" needs, with "deg 3" weakened to "at
most deg 3": the printed equality does NOT follow from Remark 10.6 alone,
since a surviving atom can sit on two broken segments and so drop to degree
two. -/
theorem r106_exists_fixedPort_in_component_of_bondAdjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {T A : Finset M.Atom} {a : M.AtomIn A}
    {x y : M.Atom} (hx : x ∈ M.componentOfAtomIn A a)
    (hadj : M.BondAdjacent x y) (hy : y ∉ T) :
    ∃ b ∈ M.componentOfAtomIn A a, (M.fixedPortsIn T b).Nonempty :=
  ⟨x, hx, M.r106_fixedPortsIn_nonempty_of_bondAdjacent hpath hadj hy⟩

/-- The same conclusion in degrees: an affected component contains an atom of
degree at most three, so it is not full. -/
theorem r106_exists_degreeIn_le_three_of_bondAdjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {T A : Finset M.Atom}
    {a : M.AtomIn A} {x y : M.Atom} (hx : x ∈ M.componentOfAtomIn A a)
    (hadj : M.BondAdjacent x y) (hy : y ∉ T) :
    ∃ b ∈ M.componentOfAtomIn A a, M.degreeIn T b ≤ 3 :=
  ⟨x, hx, M.r106_degreeIn_le_three_of_fixedPortsIn_nonempty htop hbottom
    (M.r106_fixedPortsIn_nonempty_of_bondAdjacent hpath hadj hy)⟩

/-- **Remark 10.6 for a component of a broken ov-segment.**  The ov-segment
form of the previous statement: a component that meets a maximal ov-segment
broken by the cut carries a fixed port in the cut state. -/
theorem r106_exists_fixedPort_in_component_of_segment_broken
    (M : RawIncidence) (hpath : M.LinePathWellFormed) {T A : Finset M.Atom}
    {a : M.AtomIn A} {e : M.Edge} (hbroken : ¬ M.SegmentIntact T e)
    {x : M.Atom} (hx : x ∈ M.componentOfAtomIn A a)
    (hxseg : x ∈ M.segmentAtoms e) :
    ∃ b ∈ M.componentOfAtomIn A a, (M.fixedPortsIn T b).Nonempty :=
  ⟨x, hx, M.r106_fixedPortsIn_nonempty_of_segment_broken hpath hbroken hxseg⟩

end RawIncidence

end Boltzmann.Molecule
