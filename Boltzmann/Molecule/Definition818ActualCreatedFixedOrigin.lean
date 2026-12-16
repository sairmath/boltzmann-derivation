module

public import Boltzmann.Molecule.Definition818ActualTerminalRetainedFixed
public import Boltzmann.Molecule.Definition818ActualTerminalStarOrigin
public import Boltzmann.Molecule.Definition818ActualTerminalStarNonempty
public import Boltzmann.Molecule.Definition814TerminalFreeFixedEndsAreTop

/-!
# Specified actual new fixed copies retain an earlier edge through later cuts

Formalization of Remark 8.17, locked paper printed page 74.
The arguments name the actual affected class AND its actual new fixed copy
at the current cut. Its actual fixed-output edge is constructed from the
existing carrier inverse and proved nonfree allocation, then retained
through all subsequent fixed-child cuts. The corresponding actual free
anchor is located through the full free subtree. These two literal final
edges have equal phase and strict free-before-fixed order for every input.

There is no fullness, all-C or semantic noninheritance premise. Original
fixed parameters and every isolated empty component remain in the tree.
This current-node theorem does not yet tag arbitrary deeper creation nodes
of a larger tree, identify the singleton-lowest-C anchor with the printed
external bottom edge, or assert a singular source/integral law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCreatedFixedOrigin

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualTerminalStarOrigin ActualTerminalStarNonempty ActualTerminalRetainedFixed
open TerminalFreeFixedEndsAreTop
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.AffectedSegmentPorts

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

/-- The exact specified new copy in the actual standalone fixed output;
allocation follows from its actual unselected incident atom. -/
def createdFixedOutput
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
    (copy : AffectedFixedCopy wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection edgeClass) :
    Definition73FixedEdge (generalCutOutputData data wellFormed selection false).incidence := by
  let whole := (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection).symm (Sum.inr ⟨edgeClass, copy⟩)
  have notFree : ¬ GeneralCutEdgeFree data wellFormed selection whole.val := by
    dsimp [whole]
    rw [generalCutFixedEdgeEquiv_symm_new_val]
    exact generalCut_newFixed_not_free data wellFormed selection edgeClass copy
  let edge := (generalCutOutputEdgeEquiv data wellFormed selection false).symm
    ⟨whole.val, decide_eq_false notFree⟩
  refine ⟨edge, (generalCutOutputEdgeEquiv_fixed_iff
    data wellFormed selection false edge).mpr ?_⟩
  change ((generalCutOutputEdgeEquiv data wellFormed selection false)
    ((generalCutOutputEdgeEquiv data wellFormed selection false).symm _)).val ∈ _
  rw [Equiv.apply_symm_apply]
  exact whole.property

/-- Decoding recovers the SAME actual class/copy, not an unspecified edge
with the same fixed phase or merely the same cardinality. -/
theorem createdFixedOutput_whole
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
    (copy : AffectedFixedCopy wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection edgeClass) :
    generalCutOutputFixedEdge data wellFormed selection false
      (createdFixedOutput data wellFormed selection edgeClass copy) =
      (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection).symm (Sum.inr ⟨edgeClass, copy⟩) := by
  apply Subtype.ext
  change ((generalCutOutputEdgeEquiv data wellFormed selection false)
    ((generalCutOutputEdgeEquiv data wellFormed selection false).symm _)).val = _
  rw [Equiv.apply_symm_apply]

/-- The copied boundary reads the same-class anchor of the SAME outer
free input, with all original fixed parameters left supplied. -/
theorem createdFixedOutput_phase
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
    (copy : AffectedFixedCopy wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection edgeClass)
    (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (outer : Definition73RealAssociatedVariables d
      (generalCutOutputData data wellFormed selection true).incidence) :
    generalCutOutputFixedParameters data wellFormed selection d false
        (generalCutAnchoredParameters data wellFormed selection d originalFixed outer)
        (createdFixedOutput data wellFormed selection edgeClass copy) =
      outer.1 (generalCutAnchorFreeStar data wellFormed selection edgeClass) := by
  change generalCutFixedPhaseFromFree data wellFormed selection d originalFixed outer.1
    (generalCutOutputFixedEdge data wellFormed selection false
      (createdFixedOutput data wellFormed selection edgeClass copy)) = _
  rw [createdFixedOutput_whole]
  exact generalCutFixedPhaseFromFree_new data wellFormed selection d
    originalFixed outer.1 edgeClass copy

/-- A SPECIFIED copy created at this cut has a literal terminal location
after arbitrary subsequent cuts, and reads a bond or free end in the
strictly earlier free subtree. The two locations are chosen before every
dimension and original-fixed/terminal tuple. No root fullness is required. -/
theorem specified_created_copy_earlier
    (free : CutTree (generalCutOutputData data wellFormed selection true)
      (generalCutOutputData_wellFormed data wellFormed selection true))
    (fixed : CutTree (generalCutOutputData data wellFormed selection false)
      (generalCutOutputData_wellFormed data wellFormed selection false))
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
    (copy : AffectedFixedCopy wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection edgeClass) :
    let fixedLocation := terminalRetainedFixed fixed
      (createdFixedOutput data wellFormed selection edgeClass copy)
    let freeLocation := (terminalStarSigmaEquiv free).symm
      (generalCutAnchorFreeStar data wellFormed selection edgeClass)
    terminalEquivFin (.cut selection free fixed) (Sum.inl freeLocation.1) <
        terminalEquivFin (.cut selection free fixed) (Sum.inr fixedLocation.1) ∧
      ((terminalData free freeLocation.1).incidence.edgeForm freeLocation.2.val = .bond ∨
        (terminalData free freeLocation.1).incidence.edgeForm freeLocation.2.val =
          .nonemptyEnd .free) ∧
      ∀ (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (inputs : (part : TerminalComponent (.cut selection free fixed)) →
          Definition73RealAssociatedVariables d
            (terminalData (.cut selection free fixed) part).incidence),
        terminalFixedParameters (.cut selection free fixed) d originalFixed inputs
            (Sum.inr fixedLocation.1) fixedLocation.2 =
          (inputs (Sum.inl freeLocation.1)).1 freeLocation.2 := by
  let fixedLocation := terminalRetainedFixed fixed
    (createdFixedOutput data wellFormed selection edgeClass copy)
  let anchor := generalCutAnchorFreeStar data wellFormed selection edgeClass
  let freeLocation := (terminalStarSigmaEquiv free).symm anchor
  have label : terminalStarSigmaEquiv free ⟨freeLocation.1, freeLocation.2⟩ = anchor :=
    (terminalStarSigmaEquiv free).apply_symm_apply anchor
  have nonempty :
      (terminalData free freeLocation.1).incidence.edgeForm freeLocation.2.val ≠ .emptyEnd := by
    apply (terminalStarSigmaEquiv_ne_emptyEnd_iff free freeLocation.1 freeLocation.2).mpr
    rw [label]
    exact generalCutAnchorFreeStar_ne_emptyEnd data wellFormed selection edgeClass
  refine ⟨free_before_fixed selection free fixed freeLocation.1 fixedLocation.1, ?_, ?_⟩
  · rcases ((terminalData free freeLocation.1).incidence.mem_starEdges
      freeLocation.2.val).mp freeLocation.2.property with bond | freeEnd | empty
    · exact Or.inl bond
    · exact Or.inr freeEnd
    · exact False.elim (nonempty empty)
  · intro d originalFixed inputs
    let outer := (terminalMeasurableEquiv free d).symm (fun part => inputs (Sum.inl part))
    let boundary := generalCutOutputFixedParameters data wellFormed selection d false
      (generalCutAnchoredParameters data wellFormed selection d originalFixed outer)
    change terminalFixedParameters fixed d boundary
      (fun part => inputs (Sum.inr part)) fixedLocation.1 fixedLocation.2 = _
    calc
      _ = boundary (createdFixedOutput data wellFormed selection edgeClass copy) :=
        terminalFixedParameters_retained fixed
          (createdFixedOutput data wellFormed selection edgeClass copy) d boundary
          (fun part => inputs (Sum.inr part))
      _ = outer.1 anchor := createdFixedOutput_phase data wellFormed selection edgeClass
        copy d originalFixed outer
      _ = outer.1 (terminalStarSigmaEquiv free ⟨freeLocation.1, freeLocation.2⟩) :=
        congrArg (fun edge => outer.1 edge) label.symm
      _ = (inputs (Sum.inl freeLocation.1)).1 freeLocation.2 :=
        terminalMeasurableEquiv_symm_phase free d (fun part => inputs (Sum.inl part))
          freeLocation.1 freeLocation.2

end

end Boltzmann.Molecule.ActualCreatedFixedOrigin
