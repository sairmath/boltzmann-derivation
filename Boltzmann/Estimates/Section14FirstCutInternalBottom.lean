module

public import Boltzmann.Molecule.ActualInternalCopyRoute
public import Boltzmann.Molecule.Definition814AllCSegmentSingleton
public import Boltzmann.Molecule.Definition83GeneralCutInheritedEnds
public import Boltzmann.Molecule.Definition83GeneralCutRegular
public import Boltzmann.Molecule.Cutting.Prop125Choice3

/-!
# The first actual cut's fixed bottom inputs are internal O copies

The first terminal singleton cut of an original fixed-top source can create
fixed bottom inputs in its remainder. Each such input is the own fixed copy
of a strictly internal omitted O atom. Its SAME serial top is a free end in
the SAME remainder. This is the finite carrier prerequisite for retaining
all copied inputs in the physical native source used by 14.28.

No all-C restriction is used. This file proves geometry, not a conditional
measure identity or chapter closure. In particular it does not replace a
volume integral by a pointwise contact readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutInternalBottom

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutAnchors GeneralCutFixedData GeneralCutInheritedEnds OriginalPortBridge OriginalCutIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualInternalCopyRoute

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "M" => data.incidence
local notation "S" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf S)

private theorem ordered_port_read
    (selection : Finset (M).Atom)
    (edgeClass : AffectedOriginalClass hp selection)
    (port : Incidence.OrderedPort
      (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length) :
    (generalCutData data wf selection).incidence.portEdge
        (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val) port).val =
      generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Incidence.portEdge
          (affectedSelectedIndices hp ha selection edgeClass)
          (affectedSelectedIndices_nonempty hp ha selection edgeClass) port⟩) := by
  let original := orderedOriginalBondPortEquiv hp
    (canonicalOriginalSegment hp edgeClass.val) port
  change (generalCutRaw hp ha selection).portEdge original.val = _
  rw [generalCutRaw_portEdge_affected hp ha selection ⟨edgeClass, original⟩]
  apply congrArg (generalCutEdgeNaming hp ha selection)
  apply congrArg Sum.inr
  apply congrArg (fun edge => Sigma.mk edgeClass edge)
  exact originalBondCutPortEdge_apply_ordered hp ha _
    (canonicalOriginalSegment_isMaximal hp edgeClass.val)
    (affectedClass_atoms_nonempty hp selection edgeClass) selection
    (affectedClass_selected_nonempty hp selection edgeClass) port

private theorem selected_index_zero
    (hlast : last.val + 1 = (M).atomCount)
    (edgeClass : AffectedOriginalClass hp S)
    (index : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1))
    (selected : index ∈ affectedSelectedIndices hp ha S edgeClass) : index = 0 := by
  have atLast : (atomBondCountIndexEquiv hp ha
      (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) index).val = schedule.atomAt last :=
    Finset.mem_singleton.mp ((mem_originalSelectedIndices hp ha _
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) S index).mp selected)
  by_contra nonzero
  have positive : 0 < index.val := by
    by_contra notPositive
    exact nonzero (Fin.ext (by change index.val = 0; omega))
  let port := orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val)
    (Incidence.topPort index positive)
  have owner : (M).portAtom port.val = schedule.atomAt last :=
    (orderedOriginalBondPortEquiv_atom hp ha _
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) _).trans atLast
  obtain ⟨bond, read⟩ := port.property
  have form : (M).edgeForm ((M).portEdge port.val) = .bond :=
    read ▸ bond.val.property
  have bottom := AllCSegmentSingleton.terminal_bond_port_bottom wf.linePathWellFormed.bondOrientation
    schedule last hlast port.val owner form
  have top := orderedOriginalBondPortEquiv_side hp
    (canonicalOriginalSegment hp edgeClass.val) (Incidence.topPort index positive)
  change (M).portSide port.val = .top at top
  rw [top] at bottom
  cases bottom

private theorem zero_selected
    (hlast : last.val + 1 = (M).atomCount)
    (edgeClass : AffectedOriginalClass hp S) :
    (0 : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1)) ∈
      affectedSelectedIndices hp ha S edgeClass := by
  obtain ⟨index, selected⟩ := affectedSelectedIndices_nonempty hp ha S edgeClass
  exact selected_index_zero data wf schedule last hlast edgeClass index selected ▸ selected

private theorem copy_port_read
    (edgeClass : AffectedOriginalClass hp S)
    (copy : AffectedFixedCopy hp ha S edgeClass) :
    let segment := canonicalOriginalSegment hp edgeClass.val
    let A := affectedSelectedIndices hp ha S edgeClass
    let nonempty := affectedSelectedIndices_nonempty hp ha S edgeClass
    let port := (orderedOriginalBondPortEquiv hp segment
      (Incidence.fixedCopyPort A nonempty copy)).val
    (Whole).portEdge port = generalCutEdgeNaming hp ha S
        (Sum.inr ⟨edgeClass, Sum.inr copy⟩) ∧
      (M).portSide port = if copy.val.val < (bondEdgesHighToLow segment).length
        then .bottom else .top := by
  dsimp only
  constructor
  · exact (ordered_port_read data wf S edgeClass _).trans
      (congrArg (fun output => generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, output⟩))
        (Incidence.portEdge_fixedCopyPort _ _ copy))
  · rw [orderedOriginalBondPortEquiv_side]
    exact (EdgeFormData.fixedCopy_orientation _ _ copy).2.2.2

/-- A terminal singleton cut retains a literal original fixed BOTTOM or
 creates its own internal O copy. The inherited alternative is necessary
 when the original source is the actual ALL-fixed first remainder. -/
theorem first_cut_fixed_bottom_inherited_or_internal
    (hlast : last.val + 1 = (M).atomCount)
    (edge : Definition73FixedEdge Whole) (bottom : (Whole).IsBottomEnd edge.val) :
    (∃ original : Definition73FixedEdge (M), (M).IsBottomEnd original.val ∧
      generalCutFixedEdgeEquiv hp ha S edge = Sum.inl original) ∨
    ∃ entry : Σ edgeClass : AffectedOriginalClass hp S,
      InternalUnselected (affectedSelectedIndices hp ha S edgeClass),
      internalFixedCopy data wf S entry = edge := by
  let blocks := generalCutFixedEdgeEquiv hp ha S
  obtain ⟨block, rfl⟩ := blocks.symm.surjective edge
  rcases block with original | ⟨edgeClass, copy⟩
  · have read := generalCutFixedEdgeEquiv_symm_original_val hp ha S original
    let originalEnd : ↥(M).endEdges := ⟨original.val,
      ((M).mem_endEdges _).mpr (Or.inr (Or.inl (((M).mem_fixedEndEdges _).mp original.property)))⟩
    have retained : ((blocks.symm (Sum.inl original)).val) =
        generalCutRetainedEnd hp ha S originalEnd := by
      rw [read]
      rfl
    have originalBottom : (M).IsBottomEnd original.val := by
      rw [retained] at bottom
      exact (generalCutRetainedEnd_isEndOnSide_iff hp ha S originalEnd .bottom).mp bottom
    exact Or.inl ⟨original, originalBottom, blocks.apply_symm_apply (Sum.inl original)⟩
  · have read := generalCutFixedEdgeEquiv_symm_new_val hp ha S edgeClass copy
    have positive : 0 < copy.val.val := by
      by_contra notPositive
      have zero : copy.val = 0 := Fin.ext (by change copy.val.val = 0; omega)
      exact copy.property (zero ▸ zero_selected data wf schedule last hlast edgeClass)
    have below : copy.val.val < (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length := by
      by_contra notBelow
      have portRead := copy_port_read data wf schedule last edgeClass copy
      dsimp only at portRead
      have side : (M).portSide
          (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val)
            (Incidence.fixedCopyPort (affectedSelectedIndices hp ha S edgeClass)
              (affectedSelectedIndices_nonempty hp ha S edgeClass) copy)).val = .top := by
        rw [portRead.2, ite_eq_right notBelow]
      have top : (Whole).IsTopEnd (blocks.symm (Sum.inr ⟨edgeClass, copy⟩)).val := by
        apply ((Whole).isEndOnSide_iff .top _).mpr
        refine ⟨?_, Or.inr ⟨_, ?_, side⟩⟩
        · exact ((Whole).mem_endEdges _).mpr (Or.inr (Or.inl
            (((Whole).mem_fixedEndEdges _).mp (blocks.symm (Sum.inr ⟨edgeClass, copy⟩)).property)))
        · apply ((Whole).mem_portsOfEdge _ _).mpr
          exact portRead.1.trans read.symm
      exact (Whole).not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
        (generalCutData_wellFormed data wf S).linePathWellFormed.nonemptyEndArity
        (by rw [((Whole).mem_fixedEndEdges _).mp
          (blocks.symm (Sum.inr ⟨edgeClass, copy⟩)).property]; simp) ⟨bottom, top⟩
    let internal : InternalUnselected (affectedSelectedIndices hp ha S edgeClass) :=
      ⟨copy.val, positive, below, copy.property⟩
    refine Or.inr ⟨⟨edgeClass, internal⟩, ?_⟩
    apply Subtype.ext
    exact read.symm

/-- Every actual first-cut fixed bottom has its exact internal omitted
class/index identity. Inherited fixed tops and endpoint copies are excluded
by their original/actual port sides, not by an assumed output classification. -/
theorem first_cut_fixed_bottom_internal
    (hlast : last.val + 1 = (M).atomCount)
    (fixedAreTop : ∀ edge : (M).Edge, edge ∈ (M).fixedEndEdges → (M).IsTopEnd edge)
    (edge : Definition73FixedEdge Whole) (bottom : (Whole).IsBottomEnd edge.val) :
    ∃ entry : Σ edgeClass : AffectedOriginalClass hp S,
      InternalUnselected (affectedSelectedIndices hp ha S edgeClass),
      internalFixedCopy data wf S entry = edge := by
  rcases first_cut_fixed_bottom_inherited_or_internal data wf schedule last hlast edge bottom with
    inherited | internal
  · obtain ⟨original, originalBottom, _tag⟩ := inherited
    have originalTop := fixedAreTop original.val original.property
    exact False.elim ((M).not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd (hp).nonemptyEndArity
      (by rw [((M).mem_fixedEndEdges _).mp original.property]; simp) ⟨originalBottom, originalTop⟩)
  · exact internal

private theorem internal_kind_serial
    (selection : Finset (M).Atom)
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    let segment := canonicalOriginalSegment hp edgeClass.val
    let top := (orderedOriginalBondPortEquiv hp segment
      (Incidence.topPort internal.val internal.property.1)).val
    let bottom := (orderedOriginalBondPortEquiv hp segment
      (Incidence.bottomPort internal.val internal.property.2.1)).val
    (M).atomKind ((M).portAtom top) = .O ∧ (M).SerialPortsAt top bottom := by
  dsimp only
  let segment := canonicalOriginalSegment hp edgeClass.val
  let top := orderedOriginalBondPortEquiv hp segment (Incidence.topPort internal.val internal.property.1)
  let bottom := orderedOriginalBondPortEquiv hp segment (Incidence.bottomPort internal.val internal.property.2.1)
  have atom : (M).portAtom top.val = (M).portAtom bottom.val :=
    (internal_pair_original_ports data wf selection edgeClass internal).2.2.2.2.2.1
  obtain ⟨topBond, topRead⟩ := top.property
  obtain ⟨bottomBond, bottomRead⟩ := bottom.property
  have same : (M).SameMaximalOvSegment ((M).portEdge top.val) ((M).portEdge bottom.val) := by
    rw [topRead, bottomRead]
    exact (M).sameMaximalOvSegment_trans
      ((M).sameMaximalOvSegment_symm (segment.sameMaximalOvSegment_firstEdge_of_mem
        ((mem_bondsInSegment segment topBond.val).mp topBond.property)))
      (segment.sameMaximalOvSegment_firstEdge_of_mem
        ((mem_bondsInSegment segment bottomBond.val).mp bottomBond.property))
  rcases (M).eq_or_serialPortsAt_of_sameMaximalOvSegment hp ha atom same with equal | result
  · have sides := congrArg (M).portSide equal
    rw [orderedOriginalBondPortEquiv_side, orderedOriginalBondPortEquiv_side] at sides
    cases sides
  · exact result

/-- The own fixed-bottom and free-top pair belongs to an O serial slot;
both actual cut edges stay on the remainder side. This is the specific
carrier pair to pin in the all-fixed retained backward source. -/
theorem internal_o_pair_in_remainder
    (entry : Σ edgeClass : AffectedOriginalClass hp S,
      InternalUnselected (affectedSelectedIndices hp ha S edgeClass)) :
    let segment := canonicalOriginalSegment hp entry.1.val
    let top := (orderedOriginalBondPortEquiv hp segment
      (Incidence.topPort entry.2.val entry.2.property.1)).val
    let bottom := (orderedOriginalBondPortEquiv hp segment
      (Incidence.bottomPort entry.2.val entry.2.property.2.1)).val
    (M).atomKind ((M).portAtom top) = .O ∧ (M).SerialPortsAt top bottom ∧
      (Whole).IsTopEnd (internalFreeEdge data wf S entry) ∧
      ¬ GeneralCutEdgeFree data wf S (internalFreeEdge data wf S entry) ∧
      ¬ GeneralCutEdgeFree data wf S (internalFixedCopy data wf S entry).val := by
  dsimp only
  have ports := internal_pair_original_ports data wf S entry.1 entry.2
  have serial := internal_kind_serial data wf S entry.1 entry.2
  refine ⟨serial.1, serial.2, ?_, ?_, ?_⟩
  · apply ((Whole).isEndOnSide_iff .top _).mpr
    refine ⟨((Whole).mem_endEdges _).mpr (Or.inl ports.1), Or.inr ⟨_, ?_, ports.2.2.2.1⟩⟩
    exact ((Whole).mem_portsOfEdge _ _).mpr ports.2.1
  · exact fun free => ports.2.2.2.2.2.2
      ((generalCutEdgeFree_iff_of_port data wf S _ _ ports.2.1).mp free)
  · intro free
    have selected := (generalCutEdgeFree_iff_of_port data wf S _ _ ports.2.2.1).mp free
    exact ports.2.2.2.2.2.2 (ports.2.2.2.2.2.1 ▸ selected)

end
end Boltzmann.Molecule.Section14FirstCutInternalBottom
