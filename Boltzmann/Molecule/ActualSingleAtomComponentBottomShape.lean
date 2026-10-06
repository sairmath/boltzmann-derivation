module

public import Boltzmann.Molecule.AtomBearingComponentNoEmpty
public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers

/-!
# The actual bottom carrier of a singleton complete component


Locked Definition8.11(1), printed71, and Remark8.7, printed70. The target
is the existing canonical restriction to ONE COMPLETE source component,
not an atom-only cut. An actual target atom transports to an atom of that
same source component. The established atom-bearing component theorem
then excludes empty spectators in this target, while all unselected
source components, including isolated empty edges, remain untouched.

Source well-formedness supplies the target line-path and acyclicity laws;
the literal target atom count supplies its singleton atom carrier. These
derived facts instantiate the already proved generic singleton bottom
classification for ANY genuine presentation of the actual target atom.
No atom-bearing, no-empty, bottom-shape, acyclicity, connectedness, fixed
orientation or atom-kind premise is added. This is only a carrier result,
not a source law, a fixed-chart identification or a physical assertion.

SOURCE DEPENDENCY: OrientedTwoAtomCutCarriers.single_atom_bottom_shape is
reused through its visibility-only public export in this checkpoint.
Its original proof body and statement are unchanged. The other three
private helpers in that provider remain private. This consumer derives
its component hypotheses rather than supplying a replacement interface.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleAtomComponentBottomShape

open Classical

noncomputable section

/-- A canonical complete component with exactly one actual atom has
precisely that atom's two original bottom slots, without a supplied
atom-bearing, no-empty or bottom-shape hypothesis. -/
theorem canonical_singleton_bottom_shape
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (one : (componentRestrictionData source wellFormed {component}).incidence.atomCount = 1)
    (atom : (componentRestrictionData source wellFormed {component}).incidence.Atom)
    (presentation :
      (componentRestrictionData source wellFormed {component}).incidence.Definition73AtomBranchPresentation atom)
    (edge : (componentRestrictionData source wellFormed {component}).incidence.Edge) :
    (componentRestrictionData source wellFormed {component}).incidence.IsBottomEnd edge ↔
      edge = presentation.bottomEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1 := by
  let target := componentRestrictionData source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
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
  have noEmpty : ∀ other : target.incidence.Edge,
      target.incidence.edgeForm other ≠ .emptyEnd :=
    AtomBearingComponentNoEmpty.canonical_singleton_has_no_empty_edge
      source wellFormed component hasAtom
  have cardinal : Fintype.card target.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    (unique other).trans (unique atom).symm
  exact OrientedTwoAtomCutCarriers.single_atom_bottom_shape
    targetWellFormed.linePathWellFormed targetWellFormed.parentAcyclic
    atom onlyAtom noEmpty presentation edge

end

end Boltzmann.Molecule.ActualSingleAtomComponentBottomShape
