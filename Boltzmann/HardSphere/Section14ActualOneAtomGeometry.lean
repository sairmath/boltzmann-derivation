module

public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.Section14CanonicalPresentations
public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates
public import Boltzmann.Molecule.AtomBearingComponentNoEmpty

/-!
# The original one-atom F geometry for the native Section 14 row

The actual component-root clause and the unique-layer component theorem
force every line of a one-atom F representative to pass through its sole
atom. The original line/port count therefore gives exactly two lines.
Their original top ends are the two slots of any supplied genuine atom
presentation. The canonical root-boundary family is retained literally;
its sole fixed end selects a unique slot, which may be either zero or one.

This supplies the geometry needed by the actual one-atom native readback.
No operator or kernel equality is an input or a conclusion here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualOneAtomGeometry

open Classical Boltzmann.Molecule

noncomputable section

private theorem only_atom
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (one : M.1.data.incidence.atomCount = 1)
    (atom other : M.1.data.incidence.Atom) : other = atom := by
  have cardinal : Fintype.card M.1.data.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  exact (unique other).trans (unique atom).symm

private theorem component_eq
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (first second : M.1.data.incidence.Line) :
    definition57ExactComponentOfLine M.1 first =
      definition57ExactComponentOfLine M.1 second := by
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  have rooted (line : M.1.data.incidence.Line) :
      definition57ExactComponentOfLine M.1 (M.1.section14RootLine uniqueRoot) =
        definition57ExactComponentOfLine M.1 line := by
    obtain ⟨other, otherRoot, read⟩ :=
      M.2.1.2.2.2.1 (definition57ExactComponentOfLine M.1 line)
    have same := uniqueRoot.1.unique otherRoot (M.1.section14RootLine_isRoot uniqueRoot)
    simpa only [same] using read
  exact (rooted first).symm.trans (rooted second)

/-- Every actual F line passes through the sole original atom. The
component relation retains the original particle-line identities. -/
theorem actualF_oneAtom_atomOnLine
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (one : M.1.data.incidence.atomCount = 1)
    (atom : M.1.data.incidence.Atom) (line : M.1.data.incidence.Line) :
    M.1.data.incidence.AtomOnLine atom line := by
  let pair := M.1.data.incidence.bottomPortPair M.1.wellFormed.atomsHaveTwoBottomPorts atom
  let first := M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge pair.first)
  have firstOn : M.1.data.incidence.AtomOnLine atom first :=
    ⟨pair.first, ((M.1.data.incidence.mem_bottomPortsAt atom pair.first).mp pair.first_mem).1, rfl⟩
  rcases (definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
    M.2.1.2.1 first line).mp (component_eq M first line) with equal | connected
  · exact equal ▸ firstOn
  · obtain ⟨_, other, _, _, _, onLine, _⟩ := connected
    simpa only [only_atom M one atom other] using onLine

/-- The original one-atom F representative has exactly two native lines,
including when its atom is O. No empty spectator is removed. -/
theorem actualF_oneAtom_lineCount
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (one : M.1.data.incidence.atomCount = 1) :
    M.1.data.incidence.lineCount = 2 := by
  have cardinal : Fintype.card M.1.data.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨atom, _⟩ := Fintype.card_eq_one_iff.mp cardinal
  have all : M.1.data.incidence.linesAtAtom atom = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro line
    exact (M.1.data.incidence.mem_linesAtAtom atom line).mpr
      (actualF_oneAtom_atomOnLine M one atom line)
  have count := M.1.data.incidence.card_linesAtAtom M.1.wellFormed.linePathWellFormed
    M.1.wellFormed.atomsHaveTwoTopPorts M.1.wellFormed.atomsHaveTwoBottomPorts atom
  rw [all, Finset.card_univ] at count
  simpa only [Identity.card] using count

private theorem no_bond
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (one : M.1.data.incidence.atomCount = 1)
    (edge : M.1.data.incidence.Edge) : M.1.data.incidence.edgeForm edge ≠ .bond := by
  intro form
  let bond : M.1.data.incidence.BondEdge := ⟨edge, form⟩
  let orientation := M.1.wellFormed.linePathWellFormed.bondOrientation
  have parent : M.1.data.incidence.Parent (orientation.parentAtom bond) (orientation.childAtom bond) :=
    ⟨edge, orientation.parentVia_endpoints bond⟩
  exact M.1.wellFormed.parentAcyclic.parent_ne parent
    (only_atom M one (orientation.childAtom bond) (orientation.parentAtom bond))

private theorem no_empty
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (one : M.1.data.incidence.atomCount = 1)
    (atom : M.1.data.incidence.Atom) (edge : M.1.data.incidence.Edge) :
    M.1.data.incidence.edgeForm edge ≠ .emptyEnd := by
  let component := definition57320ComponentOfAtom M.1 atom
  have member : atom ∈ M.1.data.incidence.moleculeComponentAtoms component :=
    (M.1.data.incidence.mem_moleculeComponentAtoms component atom).mpr
      ⟨definition57320EdgeOfAtom M.1 atom, .bottom, rfl,
        definition57320_edgeOfAtom_incident M.1 atom⟩
  have edgeComponent : M.1.data.incidence.moleculeComponentOfEdge edge = component :=
    (M.1.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.1.wellFormed.linePathWellFormed _ edge rfl).trans
      (definition57320_componentOfLine_eq_componentOfAtom_of_atomOnLine M.1 atom _
        (actualF_oneAtom_atomOnLine M one atom _))
  exact AtomBearingComponentNoEmpty.edge_ne_empty_of_atom_mem_component M.1.data.incidence
    M.1.wellFormed.linePathWellFormed.emptyEndArity component atom member edge edgeComponent

/-- The actual original top ends are exactly the two ordered slots of
the supplied genuine presentation; its slot order is not changed. -/
theorem actualF_oneAtom_top_shape
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (one : M.1.data.incidence.atomCount = 1)
    (atom : M.1.data.incidence.Atom)
    (presentation : M.1.data.incidence.Definition73AtomBranchPresentation atom)
    (edge : M.1.data.incidence.Edge) :
    M.1.data.incidence.IsTopEnd edge ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.topEdgeAtSlot 1 := by
  have endMember (other : M.1.data.incidence.Edge) : other ∈ M.1.data.incidence.endEdges := by
    rw [M.1.data.incidence.mem_endEdges]
    cases form : M.1.data.incidence.edgeForm other with
    | bond => exact False.elim (no_bond M one other form)
    | nonemptyEnd status => cases status <;> simp
    | emptyEnd => simp
  constructor
  · intro top
    rcases ((M.1.data.incidence.isTopEnd_iff edge).mp top).2 with empty | ⟨port, member, side⟩
    · exact False.elim (no_empty M one atom edge empty)
    · have portMember := (M.1.data.incidence.mem_topPortsAt atom port).mpr
        ⟨only_atom M one atom _, side⟩
      have incident := (M.1.data.incidence.mem_portsOfEdge edge port).mp member
      rcases presentation.top_exhaustive port portMember with first | second
      · exact Or.inl (incident.symm.trans (congrArg M.1.data.incidence.portEdge first))
      · exact Or.inr (incident.symm.trans (congrArg M.1.data.incidence.portEdge second))
  · rintro (rfl | rfl)
    · exact (M.1.data.incidence.isTopEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨presentation.topPortAtSlot 0,
          (M.1.data.incidence.mem_portsOfEdge _ _).mpr rfl,
          ((M.1.data.incidence.mem_topPortsAt atom _).mp (presentation.topPortAtSlot_mem 0)).2⟩⟩
    · exact (M.1.data.incidence.isTopEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨presentation.topPortAtSlot 1,
          (M.1.data.incidence.mem_portsOfEdge _ _).mpr rfl,
          ((M.1.data.incidence.mem_topPortsAt atom _).mp (presentation.topPortAtSlot_mem 1)).2⟩⟩

section RootBoundary

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1)
  (one : M.1.data.incidence.atomCount = 1)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M.1)
  (connected : ∀ line : M.1.data.incidence.Line,
    definition57ExactComponentOfLine M.1 (M.1.section14RootLine uniqueRoot) =
      definition57ExactComponentOfLine M.1 line)
  (hasAtom : Nonempty M.1.data.incidence.Atom)

include one

/-- The frozen canonical family on the actual root boundary exhausts
the original top carrier, including its original zero/one slot order. -/
theorem actualF_oneAtom_rootBoundary_top_shape
    (atom : M.1.data.incidence.Atom) (edge : M.1.data.incidence.Edge) :
    (M.1.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.IsTopEnd edge ↔
      edge = ((M.1.section14RootBoundary uniqueRoot connected hasAtom).section14CanonicalPresentations atom).topEdgeAtSlot 0 ∨
        edge = ((M.1.section14RootBoundary uniqueRoot connected hasAtom).section14CanonicalPresentations atom).topEdgeAtSlot 1 := by
  let original := (M.1.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom).symm
    ((M.1.section14RootBoundary uniqueRoot connected hasAtom).section14CanonicalPresentations atom)
  calc
    (M.1.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.IsTopEnd edge ↔ M.1.data.incidence.IsTopEnd edge :=
      M.1.section14RootBoundary_isEndOnSide_iff uniqueRoot connected hasAtom .top edge
    _ ↔ _ := by
      change M.1.data.incidence.IsTopEnd edge ↔
        edge = original.topEdgeAtSlot 0 ∨ edge = original.topEdgeAtSlot 1
      exact actualF_oneAtom_top_shape M one atom original edge

/-- The sole fixed root edge selects a unique slot of the frozen
canonical presentation. No assertion chooses slot zero over slot one. -/
theorem actualF_oneAtom_rootBoundary_fixed_slot
    (atom : M.1.data.incidence.Atom) :
    ∃! slot : Fin 2, ∀ edge : (M.1.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Edge,
      edge ∈ (M.1.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.fixedEndEdges ↔
        edge = ((M.1.section14RootBoundary uniqueRoot connected hasAtom).section14CanonicalPresentations atom).topEdgeAtSlot slot := by
  let rootEdge := (M.1.wellFormed.lineEndWellFormed.topEndOf (M.1.section14RootLine uniqueRoot)).1
  let presentation := (M.1.section14RootBoundary uniqueRoot connected hasAtom).section14CanonicalPresentations atom
  have rootTop : (M.1.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.IsTopEnd rootEdge :=
    (M.1.section14RootBoundary_isEndOnSide_iff uniqueRoot connected hasAtom .top rootEdge).mpr
      (M.1.wellFormed.lineEndWellFormed.topEndOf (M.1.section14RootLine uniqueRoot)).2
  have existsSlot : ∃ slot : Fin 2, rootEdge = presentation.topEdgeAtSlot slot := by
    rcases (actualF_oneAtom_rootBoundary_top_shape M one uniqueRoot connected hasAtom atom rootEdge).mp
      rootTop with first | second
    · exact ⟨0, first⟩
    · exact ⟨1, second⟩
  obtain ⟨slot, read⟩ := existsSlot
  refine ⟨slot, ?_, ?_⟩
  · intro edge
    rw [(M.1.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.mem_fixedEndEdges,
      M.1.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom edge]
    exact Iff.of_eq (congrArg (fun original => edge = original) read)
  · intro other otherShape
    have rootFixed : rootEdge ∈ (M.1.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.fixedEndEdges :=
      ((M.1.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.mem_fixedEndEdges rootEdge).mpr
        ((M.1.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom rootEdge).mpr rfl)
    apply presentation.topEdgeAtSlot_injective (M.1.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed
    exact ((otherShape rootEdge).mp rootFixed).symm.trans read

end RootBoundary

end
end Boltzmann.HardSphere.Section14ActualOneAtomGeometry
