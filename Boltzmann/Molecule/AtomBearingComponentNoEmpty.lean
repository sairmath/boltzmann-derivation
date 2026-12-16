module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.LineTraversalBoundaryEnds
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Atom-bearing complete components have no empty spectators


Locked Definition8.11 and Proposition9.3, printed71/78--82. The two-atom
seven-edge case is used on an actual complete component. Empty edges remain
separate original components; they cannot occur inside a component with an
atom. The existing canonical singleton restriction preserves every retained
edge form, so its exact two-atom/seven-edge counts imply a unique bond.

No bare atom-only shape, seven-edge count alone, fullness, C-only assumption,
physical history, new restriction constructor or source measure is used.
Components not selected by the singleton restriction are not discarded from
the original molecule. In particular isolated empty edges remain allowed there.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AtomBearingComponentNoEmpty

open Classical

noncomputable section

private theorem empty_iff_of_same_component
    (M : RawIncidence) (arity : M.EmptyEndsHaveNoPorts)
    {first second : M.Edge} (same : M.SameMoleculeComponent first second) :
    M.edgeForm first = .emptyEnd ↔ M.edgeForm second = .emptyEnd := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨atom, firstSide, secondSide, firstAt, secondAt⟩ := adjacent
      exact iff_of_false
        (M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide arity firstAt)
        (M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide arity secondAt)
  | refl edge => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- Every edge of the SAME complete component as an actual atom is nonempty.
Only the literal empty-edge port arity law is needed. -/
theorem edge_ne_empty_of_atom_mem_component
    (M : RawIncidence) (arity : M.EmptyEndsHaveNoPorts)
    (component : M.MoleculeComponent) (atom : M.Atom)
    (atComponent : atom ∈ M.moleculeComponentAtoms component)
    (edge : M.Edge) (edgeComponent : M.moleculeComponentOfEdge edge = component) :
    M.edgeForm edge ≠ .emptyEnd := by
  obtain ⟨anchor, side, anchorComponent, incidence⟩ :=
    (M.mem_moleculeComponentAtoms component atom).mp atComponent
  have same : M.SameMoleculeComponent edge anchor :=
    (M.moleculeComponentOfEdge_eq_iff edge anchor).mp
      (edgeComponent.trans anchorComponent.symm)
  intro empty
  exact M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide arity incidence
    ((empty_iff_of_same_component M arity same).mp empty)

/-- The already constructed canonical singleton restriction has no empty
edges when its original complete component contains an atom. -/
theorem canonical_singleton_has_no_empty_edge
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (hasAtom : (source.incidence.moleculeComponentAtoms component).Nonempty) :
    ∀ edge : (componentRestrictionData
        source wellFormed {component}).incidence.Edge,
      (componentRestrictionData
        source wellFormed {component}).incidence.edgeForm edge ≠ .emptyEnd := by
  obtain ⟨atom, atComponent⟩ := hasAtom
  let realization :=
    ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
      wellFormed {component}
  intro edge
  let retained := realization.edgeEquiv.symm edge
  have member := (source.mem_edgesInMoleculeComponents_iff {component} retained.1).mp
    retained.2
  have edgeComponent : source.incidence.moleculeComponentOfEdge retained.1 = component := by
    change source.incidence.moleculeComponentOfEdge retained.1 ∈ {component} at member
    exact Finset.mem_singleton.mp member
  have notEmpty := edge_ne_empty_of_atom_mem_component source.incidence
    wellFormed.linePathWellFormed.emptyEndArity component atom atComponent
    retained.1 edgeComponent
  have form : (componentRestrictionData
      source wellFormed {component}).incidence.edgeForm edge =
      source.incidence.edgeForm retained.1 := by
    simpa only [retained, Equiv.apply_symm_apply] using realization.edgeForm_map retained
  intro empty
  exact notEmpty (form.symm.trans empty)

/-- At the actual atom-bearing singleton target, the literal two-atom and
seven-edge counts force one original bond. No empty spectator is erased by
an atom-only cut, and no unique-bond premise is supplied. -/
theorem canonical_singleton_unique_bond_of_two_atoms_seven_edges
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (hasAtom : (source.incidence.moleculeComponentAtoms component).Nonempty)
    (two : (componentRestrictionData
      source wellFormed {component}).incidence.atomCount = 2)
    (seven : (componentRestrictionData
      source wellFormed {component}).incidence.edgeCount = 7) :
    ∃! bond : (componentRestrictionData
        source wellFormed {component}).incidence.Edge,
      (componentRestrictionData
        source wellFormed {component}).incidence.edgeForm bond = .bond := by
  let target := componentRestrictionData
    source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  have noEmpty := canonical_singleton_has_no_empty_edge source wellFormed component hasAtom
  have emptySet : target.incidence.emptyEndEdges = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro edge member
    exact noEmpty edge ((target.incidence.mem_emptyEndEdges edge).mp member)
  have edgeCount := target.incidence.card_edge_eq_two_mul_card_atom_add_card_line
    targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
    targetWellFormed.atomsHaveTwoBottomPorts
  have bondCount := target.incidence.card_bondEdges_add_card_line
    targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
    targetWellFormed.atomsHaveTwoBottomPorts
  have atoms : Fintype.card target.incidence.Atom = 2 := by
    simpa only [Identity.card] using two
  have edges : Fintype.card target.incidence.Edge = 7 := by
    simpa only [Identity.card] using seven
  rw [atoms, edges] at edgeCount
  rw [atoms, emptySet, Finset.card_empty] at bondCount
  have one : target.incidence.bondEdges.card = 1 := by omega
  obtain ⟨bond, singleton⟩ := Finset.card_eq_one.mp one
  refine ⟨bond, ?_, ?_⟩
  · apply (target.incidence.mem_bondEdges bond).mp
    rw [singleton]
    exact Finset.mem_singleton_self bond
  · intro edge form
    have member := (target.incidence.mem_bondEdges edge).mpr form
    rw [singleton] at member
    exact Finset.mem_singleton.mp member

end

end Boltzmann.Molecule.AtomBearingComponentNoEmpty
