module

public import Boltzmann.Molecule.Cutting.CutEffect
public import Boltzmann.Molecule.Cutting.Prop122Three

/-!
# Components of a molecule under repeated cutting

Locked source: arXiv:2408.07818v3, Definition 8.3 and Remark 8.6, printed
pages 68–69.

Definition 8.3 cuts one molecule into two.  An operation sequence
(Definition 8.10) applies such cuts repeatedly, to pieces that were cut off
as free as well as to remainders that were cut as fixed.  Remark 8.6(1)
describes what a maximal ov-segment `σ` looks like on each side after a cut
that meets both sides: on the fixed side "the ov-segment `σ` is broken", every
atom carries only ends along it and nothing can ever reconnect it; on the free
side "the ov-segments are preserved and the atoms in `M1 ∩ σ` are still
ov-adjacent along `σ` (with the `M2` atoms between them neglected)".

A component of the current molecule `M′` is therefore recorded by its atom set
together with the set of original maximal ov-segments that are broken on its
side.  The edge form carried by a port is read off this data:

* on a broken segment the port carries the end prescribed by Definition
  8.3(2b): a fixed end at a C-atom, and the canonical simple pair at an O-atom
  (fixed end on the bottom port, free end on the top port), exactly as
  `portForm` does;
* on a preserved segment the port carries a bond when the component continues
  along the segment in that port's direction, the original end when the port
  is an end of the original molecule, and a free end otherwise, exactly as
  Definition 8.3(2a) draws bonds between consecutive atoms of `A ∩ σ` and free
  ends at `p1 ≠ n+` and `ps ≠ n−`.

The two existing readings of Definition 8.3, `portForm` for the remainder of
the whole molecule and `piecePortForm` for a piece cut off that remainder, are
recovered as special cases below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Ports, ends and bonds -/

/-- A port never carries an empty end. -/
theorem edgeForm_portEdge_ne_emptyEnd (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (p : M.Port) :
    M.edgeForm (M.portEdge p) ≠ .emptyEnd := by
  classical
  intro h
  have hzero := hpath.emptyEndArity _ h
  have hmem : p ∈ M.portsOfEdge (M.portEdge p) := (M.mem_portsOfEdge _ _).mpr rfl
  have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
  omega

/-- A bond has a port on the other side of any of its ports. -/
theorem exists_other_port_of_bond (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {p : M.Port} (hbond : M.edgeForm (M.portEdge p) = .bond) :
    ∃ q : M.Port, M.portEdge q = M.portEdge p ∧ M.portSide q ≠ M.portSide p := by
  classical
  have hcard := hpath.bondOrientation.bondsHaveTwoPorts _ hbond
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hcard
  have hp : p ∈ M.portsOfEdge (M.portEdge p) := (M.mem_portsOfEdge _ _).mpr rfl
  have hx : x ∈ M.portsOfEdge (M.portEdge p) := by rw [hset]; simp
  have hy : y ∈ M.portsOfEdge (M.portEdge p) := by rw [hset]; simp
  rw [M.mem_portsOfEdge] at hx hy
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · refine ⟨y, hy, fun hside => hxy ?_⟩
    exact M.eq_of_portEdge_eq_of_portSide_eq hpath hy.symm hside.symm
  · refine ⟨x, hx, fun hside => hxy ?_⟩
    exact M.eq_of_portEdge_eq_of_portSide_eq hpath hx hside

/-- The atom at the other end of a bond is seen from either of its ports. -/
theorem seesAtom_of_bond_ports (M : RawIncidence) {p q : M.Port}
    (hedge : M.portEdge q = M.portEdge p) (hside : M.portSide q ≠ M.portSide p) :
    M.SeesAtom p (M.portAtom q) := by
  cases hp : M.portSide p with
  | bottom =>
      have hq : M.portSide q = .top := by
        cases hq : M.portSide q with
        | bottom => exact absurd (hq.trans hp.symm) hside
        | top => rfl
      exact Or.inl ⟨hp, M.portEdge p,
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hq, hedge⟩,
        Relation.ReflTransGen.refl⟩
  | top =>
      have hq : M.portSide q = .bottom := by
        cases hq : M.portSide q with
        | bottom => rfl
        | top => exact absurd (hq.trans hp.symm) hside
      exact Or.inr ⟨hp, M.portEdge p,
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hq, hedge⟩,
        Relation.ReflTransGen.refl⟩

/-- The two atoms of a bond are distinct. -/
theorem portAtom_ne_of_bond_ports (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    {p q : M.Port} (hbond : M.edgeForm (M.portEdge p) = .bond)
    (hedge : M.portEdge q = M.portEdge p) (hside : M.portSide q ≠ M.portSide p) :
    M.portAtom q ≠ M.portAtom p := by
  intro hEq
  cases hp : M.portSide p with
  | bottom =>
      have hq : M.portSide q = .top := by
        cases hq : M.portSide q with
        | bottom => exact absurd (hq.trans hp.symm) hside
        | top => rfl
      have hparent : M.Parent (M.portAtom p) (M.portAtom p) :=
        ⟨M.portEdge p, hbond, (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hp, rfl⟩,
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hEq, hq, hedge⟩⟩
      exact hacyclic _ (Relation.TransGen.single hparent)
  | top =>
      have hq : M.portSide q = .bottom := by
        cases hq : M.portSide q with
        | bottom => rfl
        | top => exact absurd (hq.trans hp.symm) hside
      have hparent : M.Parent (M.portAtom p) (M.portAtom p) :=
        ⟨M.portEdge p, hbond, (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hEq, hq, hedge⟩,
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hp, rfl⟩⟩
      exact hacyclic _ (Relation.TransGen.single hparent)

/-- Nothing is seen from a port that carries an end of the original molecule:
an end is the outermost edge of its maximal ov-segment. -/
theorem not_seesAtom_of_nonemptyEnd (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {p : M.Port} {status : EndStatus}
    (hend : M.edgeForm (M.portEdge p) = .nonemptyEnd status) (b : M.Atom) :
    ¬ M.SeesAtom p b := by
  rintro (⟨hside, low, hlow, hchain⟩ | ⟨hside, high, hhigh, hchain⟩)
  · rcases Relation.ReflTransGen.cases_tail hchain with hEq | ⟨g, _, hstep⟩
    · rw [← hEq] at hlow
      obtain ⟨q, _, hqside, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hlow
      have := M.nonemptyEnd_unique_port hpath hend hqedge rfl
      rw [this, hside] at hqside
      exact Side.noConfusion hqside
    · obtain ⟨o, _, hserial⟩ := hstep
      obtain ⟨q, _, hqside, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hserial.2.1
      have := M.nonemptyEnd_unique_port hpath hend hqedge rfl
      rw [this, hside] at hqside
      exact Side.noConfusion hqside
  · rcases Relation.ReflTransGen.cases_head hchain with hEq | ⟨g, hstep, _⟩
    · rw [← hEq] at hhigh
      obtain ⟨q, _, hqside, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hhigh
      have := M.nonemptyEnd_unique_port hpath hend hqedge rfl
      rw [this, hside] at hqside
      exact Side.noConfusion hqside
    · obtain ⟨o, _, hserial⟩ := hstep
      obtain ⟨q, _, hqside, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hserial.1
      have := M.nonemptyEnd_unique_port hpath hend hqedge rfl
      rw [this, hside] at hqside
      exact Side.noConfusion hqside

/-! ## Components -/

/-- **A component of the current molecule during an operation sequence.**
Its atoms, and the original maximal ov-segments that earlier cuts have broken
on its side (Remark 8.6(1)), recorded on edges and closed under segment
equivalence. -/
structure CutComponent (M : RawIncidence) where
  /-- The atoms of the component. -/
  atoms : Finset M.Atom
  /-- The edges whose maximal ov-segment is broken on this component's side. -/
  dead : M.Edge → Prop
  /-- Brokenness is a property of the maximal ov-segment. -/
  dead_congr : ∀ {e f : M.Edge}, M.SameMaximalOvSegment e f → dead e → dead f

namespace CutComponent

/-- The component continues along a port's segment in that port's direction. -/
def Continues (C : M.CutComponent) (p : M.Port) : Prop :=
  ∃ b ∈ C.atoms, b ≠ M.portAtom p ∧ M.SeesAtom p b

/-- The end that Definition 8.3(2b) leaves on a port of a broken segment. -/
def brokenForm (M : RawIncidence) (p : M.Port) : EdgeForm :=
  if M.atomKind (M.portAtom p) = .C then .nonemptyEnd .fixed
  else if M.portSide p = .bottom then .nonemptyEnd .fixed
  else .nonemptyEnd .free

/-- The form that a port of a preserved segment carries when the component
does not continue beyond it: the original end, or a free end in place of an
original bond (Definition 8.3(2a)). -/
def outerForm (M : RawIncidence) (p : M.Port) : EdgeForm :=
  match M.edgeForm (M.portEdge p) with
  | .bond => .nonemptyEnd .free
  | form => form

/-- **Definition 8.3 read on a component.**  The edge form carried by a port
of one of the component's atoms. -/
noncomputable def portForm (C : M.CutComponent) (p : M.Port) : EdgeForm := by
  classical
  exact if C.dead (M.portEdge p) then brokenForm M p
    else if C.Continues p then .bond
    else outerForm M p

theorem portForm_of_dead (C : M.CutComponent) {p : M.Port}
    (h : C.dead (M.portEdge p)) : C.portForm p = brokenForm M p := by
  classical
  simp [portForm, h]

theorem portForm_of_continues (C : M.CutComponent) {p : M.Port}
    (hdead : ¬ C.dead (M.portEdge p)) (h : C.Continues p) : C.portForm p = .bond := by
  classical
  simp [portForm, hdead, h]

theorem portForm_of_outer (C : M.CutComponent) {p : M.Port}
    (hdead : ¬ C.dead (M.portEdge p)) (h : ¬ C.Continues p) :
    C.portForm p = outerForm M p := by
  classical
  simp [portForm, hdead, h]

/-- The ports of one of the component's atoms that do not carry a fixed end. -/
noncomputable def nonFixedPortsAt (C : M.CutComponent) (a : M.Atom) :
    Finset M.Port := by
  classical
  exact (M.portsAtAtom a).filter fun p => C.portForm p ≠ .nonemptyEnd .fixed

/-- **Definition 8.1(2) on a component.**  The degree of one of its atoms. -/
noncomputable def degree (C : M.CutComponent) (a : M.Atom) : ℕ :=
  (C.nonFixedPortsAt a).card

/-! ## Cutting a component -/

/-- **Definition 8.3, the free side.**  The piece `A` cut off as free keeps
every preserved segment preserved (Remark 8.6(1)). -/
def piece (C : M.CutComponent) (A : Finset M.Atom) : M.CutComponent where
  atoms := A
  dead := C.dead
  dead_congr := C.dead_congr

/-- **Definition 8.3, the fixed side.**  The remainder after cutting `A` as
free: every segment that the cut meets is broken on the remainder's side
(Remark 8.6(1)); a segment lying entirely inside `A` has no port left in the
remainder, so marking it broken as well changes nothing there. -/
def remainder (C : M.CutComponent) (A : Finset M.Atom) : M.CutComponent where
  atoms := C.atoms \ A
  dead := fun e => C.dead e ∨ ∃ a ∈ A, a ∈ M.segmentAtoms e
  dead_congr := by
    intro e f h hdead
    rcases hdead with hdead | ⟨a, ha, hae⟩
    · exact Or.inl (C.dead_congr h hdead)
    · exact Or.inr ⟨a, ha, (M.segmentAtoms_congr h) ▸ hae⟩

@[simp] theorem piece_atoms (C : M.CutComponent) (A : Finset M.Atom) :
    (C.piece A).atoms = A := rfl

@[simp] theorem remainder_atoms (C : M.CutComponent) (A : Finset M.Atom) :
    (C.remainder A).atoms = C.atoms \ A := rfl

/-! ## The whole molecule and its remainders -/

/-- The remainder of the whole molecule after cutting everything outside `S`
as free: exactly the segments not intact in `S` are broken. -/
def remainderOf (M : RawIncidence) (S : Finset M.Atom) : M.CutComponent where
  atoms := S
  dead := fun e => ¬ M.SegmentIntact S e
  dead_congr := by
    intro e f h hdead hint
    exact hdead ((M.segmentIntact_congr S h).mpr hint)

/-- The whole molecule as a component: nothing is broken. -/
def whole (M : RawIncidence) : M.CutComponent := remainderOf M Finset.univ

/-- **Cutting a piece off a remainder of the whole molecule leaves the
remainder of the smaller surviving set.** -/
theorem remainder_remainderOf (M : RawIncidence) (S A : Finset M.Atom) :
    (remainderOf M S).remainder A = remainderOf M (S \ A) := by
  classical
  have hatoms : ((remainderOf M S).remainder A).atoms = (remainderOf M (S \ A)).atoms := rfl
  have hdead : ((remainderOf M S).remainder A).dead = (remainderOf M (S \ A)).dead := by
    funext e
    apply propext
    show (¬ M.SegmentIntact S e ∨ ∃ a ∈ A, a ∈ M.segmentAtoms e) ↔
      ¬ M.SegmentIntact (S \ A) e
    constructor
    · rintro (hbroken | ⟨a, haA, hae⟩)
      · exact fun hint => hbroken (hint.mono Finset.sdiff_subset)
      · intro hint
        exact (Finset.mem_sdiff.mp (hint hae)).2 haA
    · intro hbroken
      by_cases hint : M.SegmentIntact S e
      · obtain ⟨a, ha, haSA⟩ := M.exists_removed_atom_of_not_segmentIntact hbroken
        have haS : a ∈ S := hint ha
        have haA : a ∈ A := by
          by_contra h
          exact haSA (Finset.mem_sdiff.mpr ⟨haS, h⟩)
        exact Or.inr ⟨a, haA, ha⟩
      · exact Or.inl hint
  cases h₁ : (remainderOf M S).remainder A
  cases h₂ : remainderOf M (S \ A)
  rw [h₁] at hatoms hdead
  rw [h₂] at hatoms hdead
  simp only at hatoms hdead
  subst hatoms
  subst hdead
  rfl

/-- On a preserved segment, an original bond port continues into any
component containing all the segment's atoms. -/
theorem continues_of_bond (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (C : M.CutComponent) {p : M.Port}
    (hbond : M.edgeForm (M.portEdge p) = .bond)
    (hint : M.segmentAtoms (M.portEdge p) ⊆ C.atoms) : C.Continues p := by
  obtain ⟨q, hqedge, hqside⟩ := M.exists_other_port_of_bond hpath hbond
  refine ⟨M.portAtom q, hint ?_, M.portAtom_ne_of_bond_ports hacyclic hbond hqedge hqside,
    M.seesAtom_of_bond_ports hqedge hqside⟩
  rw [← hqedge]
  exact M.portAtom_mem_segmentAtoms q

/-- **`portForm` is the component reading of the remainder of the whole
molecule.** -/
theorem remainderOf_portForm (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (S : Finset M.Atom) (p : M.Port) :
    (remainderOf M S).portForm p = M.portForm S p := by
  classical
  by_cases hint : M.SegmentIntact S (M.portEdge p)
  · have hdead : ¬ (remainderOf M S).dead (M.portEdge p) := fun h => h hint
    rw [M.portForm_of_intact hint]
    cases hform : M.edgeForm (M.portEdge p) with
    | bond =>
        exact (remainderOf M S).portForm_of_continues hdead
          (continues_of_bond M hpath hacyclic _ hform hint)
    | nonemptyEnd status =>
        have hnot : ¬ (remainderOf M S).Continues p := by
          rintro ⟨b, _, _, hsees⟩
          exact M.not_seesAtom_of_nonemptyEnd hpath hform b hsees
        rw [(remainderOf M S).portForm_of_outer hdead hnot]
        simp [outerForm, hform]
    | emptyEnd => exact absurd hform (M.edgeForm_portEdge_ne_emptyEnd hpath p)
  · rw [(remainderOf M S).portForm_of_dead hint]
    unfold RawIncidence.portForm brokenForm
    simp only [hint, ite_false]

/-- **`piecePortForm` is the component reading of a piece of the remainder of
the whole molecule.**  Regularity excludes an original fixed end on a
preserved segment that leaves the piece. -/
theorem piece_remainderOf_portForm (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (S A : Finset M.Atom)
    {p : M.Port} (hp : M.portAtom p ∈ A) :
    ((remainderOf M S).piece A).portForm p = M.piecePortForm S A p := by
  classical
  by_cases hint : M.SegmentIntact S (M.portEdge p)
  · have hdead : ¬ ((remainderOf M S).piece A).dead (M.portEdge p) := fun h => h hint
    by_cases hA : M.SegmentIntact A (M.portEdge p)
    · rw [M.piecePortForm_of_inside hint hA]
      cases hform : M.edgeForm (M.portEdge p) with
      | bond =>
          exact ((remainderOf M S).piece A).portForm_of_continues hdead
            (continues_of_bond M hpath hacyclic _ hform hA)
      | nonemptyEnd status =>
          have hnot : ¬ ((remainderOf M S).piece A).Continues p := by
            rintro ⟨b, _, _, hsees⟩
            exact M.not_seesAtom_of_nonemptyEnd hpath hform b hsees
          rw [((remainderOf M S).piece A).portForm_of_outer hdead hnot]
          simp [outerForm, hform]
      | emptyEnd => exact absurd hform (M.edgeForm_portEdge_ne_emptyEnd hpath p)
    · by_cases hnext : ∃ target ∈ A, target ≠ M.portAtom p ∧ M.SeesAtom p target
      · rw [M.piecePortForm_eq_bond hint hA hnext]
        exact ((remainderOf M S).piece A).portForm_of_continues hdead hnext
      · rw [M.piecePortForm_eq_free hint hA hnext,
          ((remainderOf M S).piece A).portForm_of_outer hdead hnext]
        -- a free end and a bond agree; a fixed end is excluded by regularity
        cases hform : M.edgeForm (M.portEdge p) with
        | bond => simp [outerForm, hform]
        | nonemptyEnd status =>
            cases status with
            | free => simp [outerForm, hform]
            | fixed =>
                exfalso
                obtain ⟨c, hc, hcA⟩ := M.exists_removed_atom_of_not_segmentIntact hA
                have hne : M.portAtom p ≠ c := fun h => hcA (h ▸ hp)
                exact M.edgeForm_ne_fixed_of_two_atoms hpath hreg
                  (M.portAtom_mem_segmentAtoms p) hc hne (M.sameMaximalOvSegment_refl _)
                  hform
        | emptyEnd => exact absurd hform (M.edgeForm_portEdge_ne_emptyEnd hpath p)
  · rw [M.piecePortForm_of_broken hint, ((remainderOf M S).piece A).portForm_of_dead hint]
    unfold RawIncidence.portForm brokenForm
    simp only [hint, ite_false]

end CutComponent

end Boltzmann.Molecule.RawIncidence
