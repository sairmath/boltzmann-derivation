module

public import Boltzmann.Molecule.Definition93OriginalComponentBranchAnchoring
public import Boltzmann.Molecule.Definition93OriginalBranchSerialSlots
public import Boltzmann.Molecule.Definition93TwoAtomSevenEdgeNoEmpty

/-!
# Original complete-component geometry of the reflected Case 2


Locked Proposition9.3(2), printed80--81, Case2 and its reflected orientation: the original bottom
fixed end is serial with the common edge and the top fixed end is not.
The case premise uses only original ports, their original sides/forms,
and their common atom, before any branch presentation is chosen.
Genuine fixed-port anchoring and intrinsic seriality force bond slots1/1.
No reflected-case substitution or source-law assertion is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentCrossTopGeometry

open RawIncidence.Definition73AtomBranchPresentation

/-- The intrinsic bottom-serial/top-nonserial case derives its original
slot1/slot1 geometry without assuming an analytic reflection law. -/
theorem exists_original_cross_top_geometry
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (shape : (componentRestrictionData
      source wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (allC : (componentRestrictionData
      source wellFormed {component}).IsCMolecule)
    (seven : (componentRestrictionData
      source wellFormed {component}).incidence.edgeCount = 7)
    (serialCase : let target := componentRestrictionData source wellFormed {component}
      ∀ fixed bondPort : target.incidence.Port,
        target.incidence.edgeForm (target.incidence.portEdge fixed) = .nonemptyEnd .fixed →
        target.incidence.edgeForm (target.incidence.portEdge bondPort) = .bond →
        target.incidence.portAtom fixed = target.incidence.portAtom bondPort →
        (target.incidence.SerialPortsAt fixed bondPort ↔
          target.incidence.portSide fixed = .bottom)) :
    let target := componentRestrictionData source wellFormed {component}
    target.WellFormed ∧
      (∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd) ∧
      ∃ F G : target.incidence.Atom, ∃ bond : target.incidence.Edge,
        ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∃ fixedF fixedG : target.incidence.Port,
          F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
          target.incidence.ParentVia bond F G ∧
          target.incidence.edgeForm bond = .bond ∧
          (∀ edge, target.incidence.edgeForm edge = .bond → edge = bond) ∧
          target.incidence.atomKind F = .C ∧ target.incidence.atomKind G = .C ∧
          target.incidence.portAtom fixedF = F ∧ target.incidence.portAtom fixedG = G ∧
          target.incidence.portSide fixedF = .top ∧
          target.incidence.portSide fixedG = .bottom ∧
          target.incidence.edgeForm (target.incidence.portEdge fixedF) = .nonemptyEnd .fixed ∧
          target.incidence.edgeForm (target.incidence.portEdge fixedG) = .nonemptyEnd .fixed ∧
          (presentations F).topPortAtSlot 0 = fixedF ∧
          (presentations G).bottomPortAtSlot 1 = fixedG ∧
          (presentations F).bottomEdgeAtSlot 1 = bond ∧
          (presentations G).topEdgeAtSlot 1 = bond ∧
          (presentations F).topEdgeAtSlot 0 ≠ (presentations G).bottomEdgeAtSlot 1 ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot 1) := by
  classical
  let target := componentRestrictionData source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  obtain ⟨F, G, bond, presentations, fixedF, fixedG, parentSlot, childSlot,
      different, exhaustive, parent, uniqueBond, fixedFAtom, fixedGAtom,
      fixedFSide, fixedGSide, fixedFForm, fixedGForm, firstRead, secondRead,
      parentRead, childRead, fixedDifferent, fixedCarrier⟩ :=
    OriginalComponentBranchAnchoring.exists_anchored_original_parent_child_presentations
      source wellFormed component shape allC seven
  have flags := OriginalBranchSerialSlots.parent_child_serial_flags
    target.incidence targetWellFormed.linePathWellFormed F G presentations parentSlot childSlot
  have parentNotZero : parentSlot ≠ 0 := by
    intro equal
    have serial := flags.1.mpr equal
    rw [firstRead] at serial
    have wrongSide := (serialCase fixedF ((presentations F).bottomPortAtSlot parentSlot)
      fixedFForm
      (show target.incidence.edgeForm ((presentations F).bottomEdgeAtSlot parentSlot) = .bond
        from (congrArg target.incidence.edgeForm parentRead).trans parent.1)
      (fixedFAtom.trans ((target.incidence.mem_bottomPortsAt F _).mp
        ((presentations F).bottomPortAtSlot_mem parentSlot)).1.symm)).mp serial
    rw [fixedFSide] at wrongSide
    cases wrongSide
  have parentSlotOne : parentSlot = 1 := by
    fin_cases parentSlot
    · exact False.elim (parentNotZero rfl)
    · rfl
  have childSlotOne : childSlot = 1 := by
    apply flags.2.mp
    apply target.incidence.serialPortsAt_symm
    rw [secondRead]
    apply (serialCase fixedG ((presentations G).topPortAtSlot childSlot) fixedGForm
      (show target.incidence.edgeForm ((presentations G).topEdgeAtSlot childSlot) = .bond
        from (congrArg target.incidence.edgeForm childRead).trans parent.1) ?_).mpr fixedGSide
    exact fixedGAtom.trans ((target.incidence.mem_topPortsAt G _).mp
      ((presentations G).topPortAtSlot_mem childSlot)).1.symm
  have two : target.incidence.atomCount = 2 :=
    OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have noEmpty := TwoAtomSevenEdgeNoEmpty.no_empty_of_two_atoms_seven_edges
    target.incidence targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
    targetWellFormed.atomsHaveTwoBottomPorts two seven bond parent.1 uniqueBond
  refine ⟨targetWellFormed, noEmpty, F, G, bond, presentations, fixedF, fixedG,
    different, exhaustive, parent, parent.1, uniqueBond, allC F, allC G,
    fixedFAtom, fixedGAtom, fixedFSide, fixedGSide, fixedFForm, fixedGForm,
    firstRead, secondRead, ?_, ?_, fixedDifferent, fixedCarrier⟩
  · simpa only [parentSlotOne] using parentRead
  · simpa only [childSlotOne] using childRead

end Boltzmann.Molecule.OriginalComponentCrossTopGeometry
