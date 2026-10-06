module

public import Boltzmann.Molecule.Definition93OriginalComponentBranchAnchoring
public import Boltzmann.Molecule.Definition93OriginalBranchSerialSlots
public import Boltzmann.Molecule.Definition93TwoAtomSevenEdgeNoEmpty

/-!
# Intrinsic nonserial geometry of an original complete {33B} component


The existing fixed-port anchoring provider is reused through the
visibility-only public export consumed by the original component theorem.

Locked Definition8.11, printed71, and Proposition9.3(2), Case3,
printed81--82. The case hypothesis concerns ONLY the original ports:
an original fixed-end port is not serial with any original bond port.
Ports at different atoms cannot be serial, so on the actual unique-bond
two-atom component this is exactly the two nonserial fixed-end conditions.

Original parent-top0 / child-bottom1 anchoring then forces the literal
bond slots parent-bottom1 / child-top0. Well-formedness, the unique bond,
the exhaustive atoms, the full fixed carrier and absence of empty edges
are derived, not supplied. These are precisely the geometric inputs of
OriginalNonserialCCPaperBoxProfileOutput; an arbitrary valid schedule and
all analytic parameters/tests remain downstream. No source covariance,
reflection, physical trace or analytic output theorem is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentNonserialGeometry

open RawIncidence.Definition73AtomBranchPresentation

/-- The intrinsic neither-fixed-end-serial case on the SAME canonical
complete component supplies the literal geometry used by the nonserial
paper-box output, with no supplied presentation or no-empty premise. -/
theorem exists_original_nonserial_geometry
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (shape : (componentRestrictionData
      source wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (allC : (componentRestrictionData
      source wellFormed {component}).IsCMolecule)
    (seven : (componentRestrictionData
      source wellFormed {component}).incidence.edgeCount = 7)
    (nonserial : let target := componentRestrictionData source wellFormed {component}
      ∀ fixed bondPort : target.incidence.Port,
        target.incidence.edgeForm (target.incidence.portEdge fixed) = .nonemptyEnd .fixed →
        target.incidence.edgeForm (target.incidence.portEdge bondPort) = .bond →
        ¬ target.incidence.SerialPortsAt fixed bondPort) :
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
          (presentations G).topEdgeAtSlot 0 = bond ∧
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
    apply nonserial fixedF ((presentations F).bottomPortAtSlot parentSlot) fixedFForm
      (show target.incidence.edgeForm ((presentations F).bottomEdgeAtSlot parentSlot) = .bond
        from (congrArg target.incidence.edgeForm parentRead).trans parent.1)
    exact serial
  have childNotOne : childSlot ≠ 1 := by
    intro equal
    have serial := flags.2.mpr equal
    rw [secondRead] at serial
    apply nonserial fixedG ((presentations G).topPortAtSlot childSlot) fixedGForm
      (show target.incidence.edgeForm ((presentations G).topEdgeAtSlot childSlot) = .bond
        from (congrArg target.incidence.edgeForm childRead).trans parent.1)
    exact target.incidence.serialPortsAt_symm serial
  have parentSlotOne : parentSlot = 1 := by
    fin_cases parentSlot
    · exact False.elim (parentNotZero rfl)
    · rfl
  have childSlotZero : childSlot = 0 := by
    fin_cases childSlot
    · rfl
    · exact False.elim (childNotOne rfl)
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
  · simpa only [childSlotZero] using childRead

end Boltzmann.Molecule.OriginalComponentNonserialGeometry
