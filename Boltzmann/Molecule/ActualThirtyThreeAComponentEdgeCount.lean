module

public import Boltzmann.Molecule.AtomBearingComponentNoEmpty
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAEdgeCount

/-!
# Seven original edges in an actual complete {33A} component


Locked Definition 8.11(4), printed71, and Proposition9.3(1), complete
printed78--79. The target is the existing canonical restriction to ONE
COMPLETE source component. Its literal whole-{33A} predicate supplies an
actual target atom. The canonical realization transports this witness to
an atom of the SAME original source component. The established component
result therefore excludes empty edges inside this target.

The existing generic whole-{33A} edge-count equivalence then gives exactly
seven original edges. Its unique-bond and line-count arguments are reused,
not reproved. Target regularity remains an explicit paper premise; it is
not inferred from source well-formedness. Path laws, port arities and
parent acyclicity are inherited from the source. No seven-edge, atom-
bearing, no-empty, unique-bond, connectedness or source-law premise is
added. All unselected original components, including isolated empty
edges, remain untouched. This is a structural premise-removal result,
not an analytic estimate, cutting algorithm or physical Delta assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeAComponentEdgeCount

open Classical

noncomputable section

/-- An actual canonical complete regular whole-{33A} component has exactly
seven original edges, without supplied no-empty or edge-count hypotheses. -/
theorem canonical_singleton_edgeCount_eq_seven
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (shape : (componentRestrictionData source wellFormed {component}).incidence.PieceIsThirtyThreeA
      Finset.univ Finset.univ)
    (regular : (componentRestrictionData source wellFormed {component}).incidence.IsRegular) :
    (componentRestrictionData source wellFormed {component}).incidence.edgeCount = 7 := by
  let target := componentRestrictionData source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  obtain ⟨atom, _⟩ := shape.1
  have hasAtom : (source.incidence.moleculeComponentAtoms component).Nonempty := by
    let realization :=
      ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wellFormed {component}
    let retained := realization.atomEquiv.symm atom
    obtain ⟨anchor, side, selected, incidence⟩ :=
      (source.mem_atomsInMoleculeComponents_iff {component} retained.1).mp retained.2
    refine ⟨retained.1, (source.incidence.mem_moleculeComponentAtoms component retained.1).mpr
      ⟨anchor, side, ?_, incidence⟩⟩
    change source.incidence.moleculeComponentOfEdge anchor ∈ {component} at selected
    exact Finset.mem_singleton.mp selected
  have noEmpty : ∀ edge : target.incidence.Edge,
      target.incidence.edgeForm edge ≠ .emptyEnd :=
    AtomBearingComponentNoEmpty.canonical_singleton_has_no_empty_edge
      source wellFormed component hasAtom
  exact (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty
    target.incidence targetWellFormed.linePathWellFormed targetWellFormed.parentAcyclic
    regular targetWellFormed.atomsHaveTwoTopPorts targetWellFormed.atomsHaveTwoBottomPorts
    shape).mpr noEmpty

end

end Boltzmann.Molecule.ActualThirtyThreeAComponentEdgeCount
