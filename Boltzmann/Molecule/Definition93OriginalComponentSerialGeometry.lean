module

public import Boltzmann.Molecule.Definition93OriginalComponentThirtyThreeBFixedGeometry
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.Definition93OriginalBranchSerialSlots
public import Boltzmann.Molecule.Definition93TwoAtomSevenEdgeNoEmpty

/-!
# Original complete-component geometry of printed Case 1


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 79--80,
(9.30)--(9.34). Both original fixed ends are serial with the common edge.
This is an intrinsic statement about original ports, before presentations
are chosen. The actual complete-component geometry supplies the unique
parent bond and parent-top / child-bottom fixed ports. The existing public
fixed-port provider places BOTH fixed ports in slot0. Genuine seriality
then forces both bond slots to be0 as required by the Case1 source APIs.

No fixed shape, no-empty condition, unique bond, presentation or covariance
is assumed. No source, measure, reflected-time or physical-fiber assertion
is made. The complete original fixed carrier and all original labels remain
unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentSerialGeometry

open RawIncidence.Definition73AtomBranchPresentation

/-- Intrinsic seriality at both original fixed ends yields the actual
slot0/slot0 Case1 geometry on the same canonical complete component. -/
theorem exists_original_serial_geometry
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
        target.incidence.SerialPortsAt fixed bondPort) :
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
          (presentations G).bottomPortAtSlot 0 = fixedG ∧
          (presentations F).bottomEdgeAtSlot 0 = bond ∧
          (presentations G).topEdgeAtSlot 0 = bond ∧
          (presentations F).topEdgeAtSlot 0 ≠ (presentations G).bottomEdgeAtSlot 0 ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot 0) := by
  classical
  let target := componentRestrictionData source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  obtain ⟨F, G, bond, fixedF, fixedG, different, exhaustive, parent, uniqueBond,
      fixedFAtom, fixedGAtom, fixedFForm, fixedGForm, fixedFSide, fixedGSide,
      fixedDifferent, fixedCarrier⟩ :=
    OriginalComponentThirtyThreeBFixedGeometry.exists_original_parent_bond_and_fixed_carrier
      source wellFormed component shape allC seven
  obtain ⟨firstPresentation, firstAnchor⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port
      target.incidence targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts
      F fixedF .top fixedFAtom fixedFSide 0
  obtain ⟨secondPresentation, secondAnchor⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port
      target.incidence targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts
      G fixedG .bottom fixedGAtom fixedGSide 0
  let base : target.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty target.incidence
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts atom).some
  let presentations : target.incidence.Definition73AtomBranchPresentationFamily :=
    Function.update (Function.update base F firstPresentation) G secondPresentation
  have atFirst : presentations F = firstPresentation := by
    dsimp only [presentations]
    rw [Function.update_of_ne different, Function.update_self]
  have atSecond : presentations G = secondPresentation :=
    Function.update_self G secondPresentation (Function.update base F firstPresentation)
  have firstRead : (presentations F).topPortAtSlot 0 = fixedF := by
    rw [atFirst]
    exact firstAnchor
  have secondRead : (presentations G).bottomPortAtSlot 0 = fixedG := by
    rw [atSecond]
    exact secondAnchor
  have firstEdge : (presentations F).topEdgeAtSlot 0 = target.incidence.portEdge fixedF :=
    congrArg target.incidence.portEdge firstRead
  have secondEdge : (presentations G).bottomEdgeAtSlot 0 = target.incidence.portEdge fixedG :=
    congrArg target.incidence.portEdge secondRead
  obtain ⟨parentSlot, parentRead, _parentUnique⟩ :=
    target.incidence.existsUnique_definition73ParentBottomSlot_of_parentVia
      targetWellFormed.linePathWellFormed presentations parent
  obtain ⟨childSlot, childRead, _childUnique⟩ :=
    target.incidence.existsUnique_definition73ChildTopSlot_of_parentVia
      targetWellFormed.linePathWellFormed presentations parent
  have parentSerial := serialCase fixedF ((presentations F).bottomPortAtSlot parentSlot)
    fixedFForm
    (show target.incidence.edgeForm ((presentations F).bottomEdgeAtSlot parentSlot) = .bond
      from (congrArg target.incidence.edgeForm parentRead).trans parent.1)
    (fixedFAtom.trans ((target.incidence.mem_bottomPortsAt F _).mp
      ((presentations F).bottomPortAtSlot_mem parentSlot)).1.symm)
  have childSerial := serialCase fixedG ((presentations G).topPortAtSlot childSlot)
    fixedGForm
    (show target.incidence.edgeForm ((presentations G).topEdgeAtSlot childSlot) = .bond
      from (congrArg target.incidence.edgeForm childRead).trans parent.1)
    (fixedGAtom.trans ((target.incidence.mem_topPortsAt G _).mp
      ((presentations G).topPortAtSlot_mem childSlot)).1.symm)
  rw [← firstRead] at parentSerial
  rw [← secondRead] at childSerial
  have parentSlotZero : parentSlot = 0 :=
    (OriginalBranchSerialSlots.serial_iff_slot_eq target.incidence
      targetWellFormed.linePathWellFormed F (presentations F) parentSlot 0).mp
        (target.incidence.serialPortsAt_symm parentSerial)
  have childSlotZero : childSlot = 0 :=
    ((OriginalBranchSerialSlots.serial_iff_slot_eq target.incidence
      targetWellFormed.linePathWellFormed G (presentations G) 0 childSlot).mp childSerial).symm
  have two : target.incidence.atomCount = 2 :=
    OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have noEmpty := TwoAtomSevenEdgeNoEmpty.no_empty_of_two_atoms_seven_edges
    target.incidence targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
    targetWellFormed.atomsHaveTwoBottomPorts two seven bond parent.1 uniqueBond
  refine ⟨targetWellFormed, noEmpty, F, G, bond, presentations, fixedF, fixedG,
    different, exhaustive, parent, parent.1, uniqueBond, allC F, allC G,
    fixedFAtom, fixedGAtom, fixedFSide, fixedGSide, fixedFForm, fixedGForm,
    firstRead, secondRead, ?_, ?_, ?_, ?_⟩
  · simpa only [parentSlotZero] using parentRead
  · simpa only [childSlotZero] using childRead
  · rw [firstEdge, secondEdge]
    exact fixedDifferent
  · intro edge
    rw [firstEdge, secondEdge]
    exact fixedCarrier edge

end Boltzmann.Molecule.OriginalComponentSerialGeometry
