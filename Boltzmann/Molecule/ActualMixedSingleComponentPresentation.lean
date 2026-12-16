module

public import Boltzmann.Molecule.ActualMixedFixedPortPresentation
public import Boltzmann.Molecule.ActualSingleAtomComponentBottomShape

/-!
# Genuine mixed-fixed presentations of an actual singleton component


Locked Definition8.11(1), printed71, Remark8.7, printed70, and
Proposition9.1(1), printed75--77. On the SAME canonical singleton complete
component, the original whole-{2} predicate and literal fixed top/bottom
ports force O and choose their genuine serial presentation as TOP0/BOTTOM1.
An actual presentation family is constructed from inherited well-formedness
and updated at the sole scheduled atom to that chosen presentation.

C1577 derives the complete bottom carrier for this family from the original
source and target atom count. Thus no presentation family, atom-bearing,
no-empty, nonserial alignment, acyclicity, fixed-shape or bottom-shape
premise is supplied. Only branch order is chosen: no original side, kind,
fixed flag, atom, edge or component is changed. Other source components,
including isolated empty edges, are preserved. This is structural assembly,
not an analytic source identity, a general cut or a physical assertion.

SOURCE DEPENDENCY: The canonical bottom-carrier theorem reuses the public
OrientedTwoAtomCutCarriers.single_atom_bottom_shape, exported without
changing its original proof body or statement. No duplicate generic
proof or additional component assumption is introduced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedSingleComponentPresentation

open Classical

noncomputable section

/-- Original mixed fixed ports of a whole elementary singleton component
supply a genuine presentation family, its exact mixed fixed carrier and
its exhaustive original bottom pair, with O derived rather than assumed. -/
theorem exists_original_mixed_family_and_carriers
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData source wellFormed {component}).incidence.Definition73AtomLinearization)
    (one : (componentRestrictionData source wellFormed {component}).incidence.atomCount = 1)
    (shape : (componentRestrictionData source wellFormed {component}).incidence.PieceIsTwoAt
      Finset.univ Finset.univ (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))))
    (upper lower : (componentRestrictionData source wellFormed {component}).incidence.Port)
    (upperAtom : (componentRestrictionData source wellFormed {component}).incidence.portAtom upper =
      schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    (lowerAtom : (componentRestrictionData source wellFormed {component}).incidence.portAtom lower =
      schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    (upperSide : (componentRestrictionData source wellFormed {component}).incidence.portSide upper = .top)
    (lowerSide : (componentRestrictionData source wellFormed {component}).incidence.portSide lower = .bottom)
    (upperFixed : (componentRestrictionData source wellFormed {component}).incidence.edgeForm
      ((componentRestrictionData source wellFormed {component}).incidence.portEdge upper) =
        .nonemptyEnd .fixed)
    (lowerFixed : (componentRestrictionData source wellFormed {component}).incidence.edgeForm
      ((componentRestrictionData source wellFormed {component}).incidence.portEdge lower) =
        .nonemptyEnd .fixed) :
    let target := componentRestrictionData source wellFormed {component}
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      target.incidence.atomKind atom = .O ∧
        (presentations atom).topPortAtSlot 0 = upper ∧
        (presentations atom).bottomPortAtSlot 1 = lower ∧
        (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
          edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
          edge = (presentations atom).bottomEdgeAtSlot 1) := by
  classical
  let target := componentRestrictionData source wellFormed {component}
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  have cardinal : Fintype.card target.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    (unique other).trans (unique atom).symm
  obtain ⟨hO, presentation, upperRead, lowerRead, fixedCarrier⟩ :=
    ActualMixedFixedPortPresentation.exists_presentation_of_whole_two_mixed_fixed_ports
      target.incidence targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
      targetWellFormed.atomsHaveTwoBottomPorts atom onlyAtom shape upper lower
      upperAtom lowerAtom upperSide lowerSide upperFixed lowerFixed
  let base : target.incidence.Definition73AtomBranchPresentationFamily := fun other =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty target.incidence
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts other).some
  let presentations : target.incidence.Definition73AtomBranchPresentationFamily :=
    Function.update base atom presentation
  have atAtom : presentations atom = presentation := Function.update_self atom presentation base
  refine ⟨presentations, hO, ?_, ?_, ?_, ?_⟩
  · rw [atAtom]
    exact upperRead
  · rw [atAtom]
    exact lowerRead
  · intro edge
    rw [atAtom]
    exact fixedCarrier edge
  · intro edge
    exact ActualSingleAtomComponentBottomShape.canonical_singleton_bottom_shape
      source wellFormed component one atom (presentations atom) edge

end

end Boltzmann.Molecule.ActualMixedSingleComponentPresentation
