module

public import Boltzmann.Molecule.Section14FixedTopPeelCertificate
public import Boltzmann.Molecule.Section14RootSegmentInput
public import Boltzmann.Molecule.Section14RootSegmentNoTwo
public import Boltzmann.Molecule.AtomBearingComponentNoEmpty

/-!
# The peel certificate of the Section 14 regularized molecule (node B4)

Locked arXiv:2408.07818v3, Section 14.3 Point 4 (printed p. 175, Figure 64)
and Definition 8.11 (printed p. 71).

The Point 4 regularized molecule splits exactly the bonds of the root's maximal
ov-segment: the upper port gets a free end, the lower port a fixed (top) end.
Every fixed end of the regularized molecule is therefore the root end or a
split-top copy, a top end whose O-atom serial bottom partner lies on the same
root ov-segment and is itself an end (a split-bottom free end or an original
end). So every certificate step is read off the shape of the cutting step:

* `RawIncidence.section14_not_seesAtom_of_bottom_end`: a bottom port whose edge
  is not a bond sees no atom;
* `Section14RootSegment.incidence_fixed_portSide_top`: every fixed end of the
  regularized incidence is at a top port;
* `Section14RootSegment.incidence_oFixedTopsBlind`: gap (G2) is closed;
* `LabeledMolecule.section14RegularizedData_peelOfShape`: every `{2}`, `{3}` or
  `{33A}` step of the regularized molecule carries the peel certificate;
* `LabeledMolecule.section14RegularizedData_noEmpty`: the regularized molecule of
  a connected single-root input with an atom has no empty end.

No law and no estimate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

/-- A bottom port whose edge is not a bond sees no atom: its edge is a nonempty
end, whose only port is the bottom port itself. -/
theorem RawIncidence.section14_not_seesAtom_of_bottom_end {M : RawIncidence}
    (path : M.LinePathWellFormed) {q : M.Port} (side : M.portSide q = .bottom)
    (notBond : M.edgeForm (M.portEdge q) ≠ .bond) (b : M.Atom) : ¬ M.SeesAtom q b := by
  have onlyQ : ∀ r : M.Port, M.portEdge r = M.portEdge q → r = q := by
    intro r same
    have memberR : r ∈ M.portsOfEdge (M.portEdge q) := (M.mem_portsOfEdge _ r).mpr same
    have memberQ : q ∈ M.portsOfEdge (M.portEdge q) := (M.mem_portsOfEdge _ q).mpr rfl
    cases form : M.edgeForm (M.portEdge q) with
    | bond => exact absurd form notBond
    | nonemptyEnd status =>
        have card := path.nonemptyEndArity _ status form
        exact Finset.card_le_one.mp card.le r memberR q memberQ
    | emptyEnd =>
        have zero := path.emptyEndArity _ form
        rw [Finset.card_eq_zero] at zero
        rw [zero] at memberQ
        exact absurd memberQ (Finset.notMem_empty q)
  have noTop : ∀ o : M.Atom, ¬ M.EdgeAtAtomOnSide o .top (M.portEdge q) := by
    intro o incident
    obtain ⟨r, _, sideR, edgeR⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp incident
    rw [onlyQ r edgeR, side] at sideR
    cases sideR
  rintro (⟨_, low, incident, reach⟩ | ⟨top, _⟩)
  · rcases Relation.ReflTransGen.cases_tail reach with same | ⟨middle, _, step⟩
    · rw [← same] at incident
      exact noTop b incident
    · obtain ⟨o, _, serial⟩ := step
      exact noTop o serial.2.1
  · rw [side] at top
    cases top

namespace Section14RootSegment

open RetainedFixedTopDisintegration

variable {M : RawIncidence} (root : FixedTopEdge M)

/-- The form of a port's edge in the regularized incidence is the form of its
split target. -/
theorem incidence_portEdge_form (port : M.Port) :
    (incidence root).edgeForm ((incidence root).portEdge port) =
      edgeForm root (portTarget root port) :=
  raw_edgeForm_named root (portTarget root port)

/-- **Every fixed end of the regularized incidence is at a top port.** -/
theorem incidence_fixed_portSide_top (path : M.LinePathWellFormed)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (p : M.Port)
    (fixed : (incidence root).edgeForm ((incidence root).portEdge p) = .nonemptyEnd .fixed) :
    (incidence root).portSide p = .top := by
  rw [incidence_portEdge_form] at fixed
  change M.portSide p = .top
  by_cases split : SplitAt root (M.portEdge p)
  · have target : portTarget root p = .inr (⟨M.portEdge p, split⟩, M.portSide p) :=
      (portTarget_split_iff root p ⟨_, split⟩ _).mpr ⟨rfl, rfl⟩
    rw [target] at fixed
    cases hs : M.portSide p with
    | top => rfl
    | bottom =>
        rw [hs] at fixed
        cases fixed
  · have target : portTarget root p = .inl ⟨M.portEdge p, split⟩ :=
      (portTarget_unchanged_iff root p ⟨_, split⟩).mpr rfl
    rw [target] at fixed
    have isRoot : M.portEdge p = root.1.1 := uniqueFixed _ fixed
    obtain ⟨_, endSide⟩ := (M.mem_topEndEdges root.1.1).mp root.1.2
    rcases endSide with empty | ⟨r, member, topR⟩
    · rw [← isRoot] at empty
      change M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed at fixed
      rw [fixed] at empty
      cases empty
    · have fixedRoot : M.edgeForm root.1.1 = .nonemptyEnd .fixed := by
        rw [← isRoot]
        exact fixed
      have card := path.nonemptyEndArity _ .fixed fixedRoot
      have memberP : p ∈ M.portsOfEdge root.1.1 := (M.mem_portsOfEdge _ p).mpr isRoot
      rw [Finset.card_le_one.mp card.le r member p memberP] at topR
      exact topR

/-- **Gap (G2) is closed for the regularized incidence.** At an O-atom, the
bottom port serial to a fixed top end lies on the root ov-segment, hence is an
end and sees no atom. -/
theorem incidence_oFixedTopsBlind (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1) :
    (incidence root).Section14OFixedTopsBlind := by
  intro p q kind serial side fixed b
  apply RawIncidence.section14_not_seesAtom_of_bottom_end
    (incidence_linePathWellFormed root path acyclic) side
  have sameI := (incidence root).sameMaximalOvSegment_of_serialPortsAt kind serial
  have sameM := incidence_port_same_segment_original root p q sameI
  have rootP : M.SameMaximalOvSegment root.1.1 (M.portEdge p) := by
    by_cases split : SplitAt root (M.portEdge p)
    · exact split.2
    · have target : portTarget root p = .inl ⟨M.portEdge p, split⟩ :=
        (portTarget_unchanged_iff root p ⟨_, split⟩).mpr rfl
      rw [incidence_portEdge_form, target] at fixed
      have isRoot : M.portEdge p = root.1.1 := uniqueFixed _ fixed
      rw [isRoot]
      exact M.sameMaximalOvSegment_refl _
  have rootQ := M.sameMaximalOvSegment_trans rootP sameM
  rw [incidence_portEdge_form]
  by_cases bond : M.edgeForm (M.portEdge q) = .bond
  · have split : SplitAt root (M.portEdge q) := ⟨bond, rootQ⟩
    have target : portTarget root q = .inr (⟨M.portEdge q, split⟩, .bottom) :=
      (portTarget_split_iff root q ⟨_, split⟩ .bottom).mpr ⟨rfl, side⟩
    rw [target]
    exact EdgeForm.noConfusion
  · have split : ¬ SplitAt root (M.portEdge q) := fun s => bond s.1
    have target : portTarget root q = .inl ⟨M.portEdge q, split⟩ :=
      (portTarget_unchanged_iff root q ⟨_, split⟩).mpr rfl
    rw [target]
    exact bond

end Section14RootSegment

namespace LabeledMolecule

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)

/-- **Every step shape of the regularized molecule carries the peel
certificate.** Every `{2}`, `{3}` or `{33A}` step `(S, A)` of the Point 4
regularized molecule satisfies `Section14FixedTopPeelStep S A` (a `{33A}` pair in
its witness order). No hypothesis on the cutting run is needed. -/
theorem section14RegularizedData_peelOfShape :
    ∀ S A : Finset (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.Atom,
      ((M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsTwo S A ∨
        (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsThree S A ∨
        (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsThirtyThreeA
          S A) →
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.Section14FixedTopPeelStep
        S A := by
  intro S A shape
  let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  have uniqueFixed := M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom
  exact RawIncidence.section14FixedTopPeelStep_of_shape
    (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
      boundary.wellFormed.parentAcyclic)
    (M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks)
    (Section14RootSegment.incidence_atomsHaveTwoTopPorts root boundary.wellFormed.atomsHaveTwoTopPorts)
    (Section14RootSegment.incidence_atomsHaveTwoBottomPorts root
      boundary.wellFormed.atomsHaveTwoBottomPorts)
    (fun p fixed => Section14RootSegment.incidence_fixed_portSide_top root
      boundary.wellFormed.linePathWellFormed uniqueFixed p fixed)
    (Section14RootSegment.incidence_oFixedTopsBlind root boundary.wellFormed.linePathWellFormed
      boundary.wellFormed.parentAcyclic uniqueFixed)
    shape

/-- **The regularized molecule has no empty end.** A connected single-root input
with an atom has no empty end (every line meets the atom-bearing root
component); the root-boundary marking keeps every form but turns free ends
free, and the Point 4 split only creates nonempty ends. -/
theorem section14RegularizedData_noEmpty :
    ∀ edge : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.Edge,
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.edgeForm edge ≠
        .emptyEnd := by
  have originalNoEmpty : ∀ edge : M.data.incidence.Edge, M.data.incidence.edgeForm edge ≠ .emptyEnd := by
    obtain ⟨atom⟩ := hasAtom
    obtain ⟨port, portMember⟩ := Finset.card_pos.mp
      (show 0 < (M.data.incidence.bottomPortsAt atom).card by
        rw [M.wellFormed.atomsHaveTwoBottomPorts atom]; norm_num)
    let component := HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot)
    have atComponent : atom ∈ M.data.incidence.moleculeComponentAtoms component := by
      apply (M.data.incidence.mem_moleculeComponentAtoms component atom).mpr
      refine ⟨M.data.incidence.portEdge port, .bottom, ?_, port, portMember, rfl⟩
      exact (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        M.wellFormed.linePathWellFormed _ _ rfl).trans (connected _).symm
    intro edge
    apply AtomBearingComponentNoEmpty.edge_ne_empty_of_atom_mem_component
      M.data.incidence M.wellFormed.linePathWellFormed.emptyEndArity component atom atComponent edge
    exact (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.wellFormed.linePathWellFormed _ _ rfl).trans (connected _).symm
  let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
  have boundaryNoEmpty (edge : boundary.data.incidence.Edge) :
      boundary.data.incidence.edgeForm edge ≠ .emptyEnd := by
    change (if edge ∈ ({(M.wellFormed.lineEndWellFormed.topEndOf
      (M.section14RootLine uniqueRoot)).val} : Finset M.data.incidence.Edge)
      then EdgeForm.nonemptyEnd .fixed else
      match M.data.incidence.edgeForm edge with
      | .nonemptyEnd _ => .nonemptyEnd .free
      | form => form) ≠ .emptyEnd
    split_ifs
    · decide
    · cases form : M.data.incidence.edgeForm edge with
      | bond => decide
      | nonemptyEnd status => exact EdgeForm.noConfusion
      | emptyEnd => exact False.elim (originalNoEmpty edge form)
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  intro edge
  change (Section14RootSegment.raw root).edgeForm edge ≠ .emptyEnd
  obtain ⟨original | ⟨original, side⟩, rfl⟩ := (Section14RootSegment.edgeNaming root).surjective edge
  · rw [Section14RootSegment.raw_edgeForm_named]
    exact boundaryNoEmpty original.val
  · rw [Section14RootSegment.raw_edgeForm_named]
    cases side with
    | bottom => exact EdgeForm.noConfusion
    | top => exact EdgeForm.noConfusion

end LabeledMolecule

end Boltzmann.Molecule
