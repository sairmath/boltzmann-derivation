module

public import Boltzmann.Molecule.Cutting.Mono
public import Boltzmann.Molecule.Cutting.PostCutAdjacency

/-!
# Actual parent bonds in the fixed current state

The parent relation below keeps the intact-segment witness of an actual
post-cut bond.  Its branching bound counts the top ports of the child in the
same state.  At a degree-three C-atom, the local no-bottom condition places
its fixed port on top.  At an O-atom, regularity supplies a free port serial
with its fixed port, so one top port again cannot carry a surviving bond.

The bound is independent of a choice of parent carrier, atom kinds, and
NoTwo.  It is a local input for selecting a region, not a DOWN execution or
a quantitative gain statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- An actual parent bond in the displayed current state. -/
def proposition1218LiveParent (M : RawIncidence) (S : Finset M.Atom)
    (a b : M.Atom) : Prop :=
  ∃ e : M.Edge, M.SegmentIntact S e ∧ M.ParentVia e a b

/-- The actual parents selected from an arbitrary carrier. -/
noncomputable def proposition1218LiveParents (M : RawIncidence)
    (S C : Finset M.Atom) (n : M.Atom) : Finset M.Atom := by
  classical
  exact C.filter fun p => M.proposition1218LiveParent S p n

theorem p1218_parent_of_liveParent (M : RawIncidence)
    {S : Finset M.Atom} {a b : M.Atom}
    (h : M.proposition1218LiveParent S a b) : M.Parent a b := by
  obtain ⟨e, _, hvia⟩ := h
  exact ⟨e, hvia⟩

theorem p1218_postCutBondAdjacent_iff_liveParent (M : RawIncidence)
    (S : Finset M.Atom) (a b : M.Atom) :
    M.PostCutBondAdjacent S a b ↔
      M.proposition1218LiveParent S a b ∨
        M.proposition1218LiveParent S b a := by
  constructor
  · rintro ⟨e, hintact, hvia | hvia⟩
    · exact Or.inl ⟨e, hintact, hvia⟩
    · exact Or.inr ⟨e, hintact, hvia⟩
  · rintro (⟨e, hintact, hvia⟩ | ⟨e, hintact, hvia⟩)
    · exact ⟨e, hintact, Or.inl hvia⟩
    · exact ⟨e, hintact, Or.inr hvia⟩

theorem p1218_mem_of_liveParent (M : RawIncidence)
    {S : Finset M.Atom} {a b : M.Atom}
    (h : M.proposition1218LiveParent S a b) : a ∈ S ∧ b ∈ S :=
  M.mem_of_postCutBondAdjacent
    ((M.p1218_postCutBondAdjacent_iff_liveParent S a b).mpr (Or.inl h))

@[simp] theorem p1218_mem_liveParents (M : RawIncidence)
    (S C : Finset M.Atom) (n p : M.Atom) :
    p ∈ M.proposition1218LiveParents S C n ↔
      p ∈ C ∧ M.proposition1218LiveParent S p n := by
  classical
  simp [proposition1218LiveParents]

theorem p1218_liveParents_subset (M : RawIncidence)
    (S C : Finset M.Atom) (n : M.Atom) :
    M.proposition1218LiveParents S C n ⊆ C := by
  intro p hp
  exact ((M.p1218_mem_liveParents S C n p).mp hp).1

/-- The actual top port retains the opposite endpoint of the same bond. -/
theorem p1218_liveParent_top_port (M : RawIncidence)
    {S : Finset M.Atom} {a n : M.Atom}
    (h : M.proposition1218LiveParent S a n) :
    ∃ p : M.Port, M.portAtom p = n ∧ M.portSide p = .top ∧
      M.portForm S p = .bond ∧
        M.EdgeAtAtomOnSide a .bottom (M.portEdge p) := by
  obtain ⟨e, hintact, hbond, hparent, hchild⟩ := h
  obtain ⟨p, hpn, hside, hpedge⟩ :=
    M.exists_port_of_edgeAtAtomOnSide hchild
  refine ⟨p, hpn, hside, ?_, ?_⟩
  · have hpintact : M.SegmentIntact S (M.portEdge p) := by
      rw [hpedge]
      exact hintact
    rw [M.portForm_of_intact hpintact, hpedge]
    exact hbond
  · rw [hpedge]
    exact hparent

/-- Different parent atoms occupy different actual top ports. -/
theorem p1218_liveParents_card_le_top_bond_ports (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (S C : Finset M.Atom) (n : M.Atom) :
    (M.proposition1218LiveParents S C n).card ≤
      ((M.topPortsAt n).filter fun p => M.portForm S p = .bond).card := by
  classical
  let parents := M.proposition1218LiveParents S C n
  have hports (a : ↥parents) : ∃ p : M.Port,
      M.portAtom p = n ∧ M.portSide p = .top ∧
        M.portForm S p = .bond ∧
          M.EdgeAtAtomOnSide a.1 .bottom (M.portEdge p) :=
    M.p1218_liveParent_top_port
      (((M.p1218_mem_liveParents S C n a.1).mp a.2).2)
  let f (a : ↥parents) : M.Port := Classical.choose (hports a)
  have hf (a : ↥parents) := Classical.choose_spec (hports a)
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have ha : M.EdgeAtAtomOnSide a.1 .bottom (M.portEdge (f a)) :=
      (hf a).2.2.2
    have hb : M.EdgeAtAtomOnSide b.1 .bottom (M.portEdge (f b)) :=
      (hf b).2.2.2
    rw [← hab] at hb
    exact hpath.eq_atom_of_edgeAtAtomOnSide ha hb
  have hmem (a : ↥parents) :
      f a ∈ (M.topPortsAt n).filter fun p => M.portForm S p = .bond := by
    exact Finset.mem_filter.mpr
      ⟨(M.mem_topPortsAt n (f a)).mpr ⟨(hf a).1, (hf a).2.1⟩,
        (hf a).2.2.1⟩
  have hcard := Fintype.card_le_of_injective
    (fun a : ↥parents =>
      (⟨f a, hmem a⟩ :
        ↥((M.topPortsAt n).filter fun p => M.portForm S p = .bond)))
    (fun _ _ hab => hinj (congrArg Subtype.val hab))
  simpa only [Fintype.card_coe] using hcard

/-- A degree-three atom with the local C-bottom condition has a top port
which does not carry a bond in this same current state. -/
theorem p1218_exists_top_nonbond_of_degree_three (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {n : M.Atom} (hn : n ∈ S)
    (noBottom : ∀ p : M.Port, M.portAtom p = n →
      M.atomKind n = .C → M.portSide p = .bottom →
        M.portForm S p ≠ .nonemptyEnd .fixed)
    (hdeg : M.degreeIn S n = 3) :
    ∃ p ∈ M.topPortsAt n, M.portForm S p ≠ .bond := by
  classical
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S n
  have hcard : (M.fixedPortsIn S n).card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (M.fixedPortsIn S n).card by omega)
  obtain ⟨hpn, hfix⟩ := (M.mem_fixedPortsIn S n p).mp hp
  cases hside : M.portSide p with
  | top =>
      refine ⟨p, (M.mem_topPortsAt n p).mpr ⟨hpn, hside⟩, ?_⟩
      rw [hfix]
      exact EdgeForm.noConfusion
  | bottom =>
      cases hkind : M.atomKind n with
      | C => exact False.elim (noBottom p hpn hkind hside hfix)
      | O =>
          have hpS : M.portAtom p ∈ S := hpn ▸ hn
          have hpO : M.atomKind (M.portAtom p) = .O := by rw [hpn, hkind]
          obtain ⟨q, hserial, hfree⟩ := M.isRegularIn hpath hreg S p hpS hpO hfix
          have hqn : M.portAtom q = n := hserial.1.symm.trans hpn
          have hqside : M.portSide q = .top := by
            cases hq : M.portSide q with
            | top => rfl
            | bottom => exact False.elim (hserial.2.1 (hside.trans hq.symm))
          refine ⟨q, (M.mem_topPortsAt n q).mpr ⟨hqn, hqside⟩, ?_⟩
          rw [hfree]
          exact EdgeForm.noConfusion

/-- Local live-parent branching, with one unit reserved at a degree-three
atom.  No degree restriction is needed at unmarked atoms. -/
theorem p1218_liveParents_mark_card_le_two_at (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (C : Finset M.Atom) {S : Finset M.Atom} {n : M.Atom} (hn : n ∈ S)
    (noBottom : ∀ p : M.Port, M.portAtom p = n →
      M.atomKind n = .C → M.portSide p = .bottom →
        M.portForm S p ≠ .nonemptyEnd .fixed) :
    (M.proposition1218LiveParents S C n).card +
      (if M.degreeIn S n = 3 then 1 else 0) ≤ 2 := by
  classical
  have hparents := M.p1218_liveParents_card_le_top_bond_ports hpath S C n
  by_cases hdeg : M.degreeIn S n = 3
  · obtain ⟨p, hp, hnotbond⟩ :=
      M.p1218_exists_top_nonbond_of_degree_three hpath hreg htop hbottom hn noBottom hdeg
    have hsub : (M.topPortsAt n).filter (fun q => M.portForm S q = .bond) ⊆
        (M.topPortsAt n).erase p := by
      intro q hq
      obtain ⟨hqtop, hqbond⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_erase.mpr ⟨?_, hqtop⟩
      intro hqp
      subst q
      exact hnotbond hqbond
    have hcap := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp, M.card_topPortsAt htop n] at hcap
    simp only [ite_eq_left hdeg]
    omega
  · have hcap := Finset.card_le_card
      (Finset.filter_subset (fun p => M.portForm S p = .bond) (M.topPortsAt n))
    rw [M.card_topPortsAt htop n] at hcap
    simp only [ite_eq_right hdeg]
    omega

/-- The branching input on any lower carrier in the fixed state.  The
parent carrier is arbitrary, so this also applies to every component or
selected subcarrier without a separate cardinality comparison. -/
theorem p1218_liveParents_mark_card_le_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (C : Finset M.Atom) {S L : Finset M.Atom} (hLS : L ⊆ S)
    {n : M.Atom} (hn : n ∈ L) (noBottom : M.NoCBottomFixedEndIn S L) :
    (M.proposition1218LiveParents S C n).card +
      (if M.degreeIn S n = 3 then 1 else 0) ≤ 2 := by
  apply M.p1218_liveParents_mark_card_le_two_at hpath hreg htop hbottom C (hLS hn)
  intro p hpn hC hside
  have hpL : M.portAtom p ∈ L := hpn ▸ hn
  have hpC : M.atomKind (M.portAtom p) = .C := by rw [hpn, hC]
  exact noBottom p hpL hpC hside

end Boltzmann.Molecule.RawIncidence
