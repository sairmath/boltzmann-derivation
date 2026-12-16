module

public import Boltzmann.Molecule.ActualInternalCopyRoute
public import Boltzmann.Molecule.Definition818ActualCreatedFixedOrigin
public import Boltzmann.Molecule.Definition814ActualCutStarVectorSplit
public import Boltzmann.Molecule.Definition83GeneralCutRegular
public import Boltzmann.Molecule.Cutting.Prop125Choice3

/-!
# Actual affected STAR coordinates on the fixed side have their own copied end

For a single actual cut, a nonfixed coordinate of an affected original class
allocated to the fixed output is precisely an internal omitted O simple-pair
member. Its partner is the newly created fixed copy at that SAME omitted atom.
The actual two edges lie in the SAME output maximal ov-class. In particular,
the original bond carried by this STAR coordinate is now a free end, not a
native output bond. This is local geometry for the later terminal copy-factor
identification, not a global tree coverage or singular measure theorem.

Draft released to root without compilation; root owns the only compiler.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutCopyStarCoverage

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData GeneralCutFixedData GeneralCutAnchors
open OriginalPortBridge OriginalCutIncidence GeneralCutRegular
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualInternalCopyRoute ActualCreatedFixedOrigin ActualCutStarVectorSplit

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf selection false)

private theorem ordered_port_readback
    (edgeClass : AffectedOriginalClass hp selection)
    (port : Incidence.OrderedPort
      (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length) :
    (Whole).portEdge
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
    (affectedClass_atoms_nonempty hp selection edgeClass)
    selection (affectedClass_selected_nonempty hp selection edgeClass) port

private theorem named_selected_port_free
    (edgeClass : AffectedOriginalClass hp selection)
    (port : Incidence.OrderedPort
      (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length)
    (selected : port.val.1 ∈ affectedSelectedIndices hp ha selection edgeClass) :
    GeneralCutEdgeFree data wf selection
      (generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Incidence.portEdge
          (affectedSelectedIndices hp ha selection edgeClass)
          (affectedSelectedIndices_nonempty hp ha selection edgeClass) port⟩)) := by
  let actual := (orderedOriginalBondPortEquiv hp
    (canonicalOriginalSegment hp edgeClass.val) port).val
  apply (generalCutEdgeFree_iff_of_port data wf selection _ actual
    (ordered_port_readback data wf selection edgeClass port)).mpr
  rw [orderedOriginalBondPortEquiv_atom hp ha _
    (canonicalOriginalSegment_isMaximal hp edgeClass.val)
    (affectedClass_atoms_nonempty hp selection edgeClass)]
  exact (mem_originalSelectedIndices hp ha _
    (canonicalOriginalSegment_isMaximal hp edgeClass.val)
    (affectedClass_atoms_nonempty hp selection edgeClass) selection port.val.1).mp selected

/-- Actual fixed-side allocation rules out both selected-chain constructors;
the surviving nonfixed label is an internal omitted simple-pair member. -/
theorem nonfixed_not_free_is_internal
    (edgeClass : AffectedOriginalClass hp selection)
    (edge : AffectedNonfixedCutEdge hp ha selection edgeClass)
    (notFree : ¬ GeneralCutEdgeFree data wf selection
      (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, edge.val⟩))) :
    ∃ internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass),
      edge.val = Sum.inl (Sum.inr (Sum.inr internal)) := by
  rcases edge with ⟨(down | boundary | internal) | fixed, nonfixed⟩
  · exfalso
    apply notFree
    have free := named_selected_port_free data wf selection edgeClass
      (Incidence.bottomPort down.val down.property.2) down.property.1
    rwa [Incidence.portEdge_selected_bottom _ _ down.val
      down.property.1 down.property.2] at free
  · exfalso
    apply notFree
    have free := named_selected_port_free data wf selection edgeClass
      (Incidence.topPort
        (anchor (affectedSelectedIndices hp ha selection edgeClass)
          (affectedSelectedIndices_nonempty hp ha selection edgeClass)) boundary.property)
      (anchor_mem (affectedSelectedIndices hp ha selection edgeClass)
        (affectedSelectedIndices_nonempty hp ha selection edgeClass))
    rw [Incidence.portEdge_anchor_top] at free
    exact free
  · exact ⟨internal, rfl⟩
  · exact False.elim (nonfixed rfl)

/-- The omitted internal free member and its own newly copied end lie in
one actual maximal O-class; kind and seriality follow from original ports. -/
theorem internal_free_same_class_copy
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    (Whole).SameMaximalOvSegment
      (internalFreeEdge data wf selection ⟨edgeClass, internal⟩)
      (internalFixedCopy data wf selection ⟨edgeClass, internal⟩).val := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let top := orderedOriginalBondPortEquiv hp segment
    (Incidence.topPort internal.val internal.property.1)
  let bottom := orderedOriginalBondPortEquiv hp segment
    (Incidence.bottomPort internal.val internal.property.2.1)
  have ports := internal_pair_original_ports data wf selection edgeClass internal
  obtain ⟨topBond, topEdge⟩ := top.property
  obtain ⟨bottomBond, bottomEdge⟩ := bottom.property
  have sameOriginal : (M).SameMaximalOvSegment ((M).portEdge top.val)
      ((M).portEdge bottom.val) := by
    rw [topEdge, bottomEdge]
    exact (M).sameMaximalOvSegment_trans
      ((M).sameMaximalOvSegment_symm (segment.sameMaximalOvSegment_firstEdge_of_mem
        ((mem_bondsInSegment segment topBond.val).mp topBond.property)))
      (segment.sameMaximalOvSegment_firstEdge_of_mem
        ((mem_bondsInSegment segment bottomBond.val).mp bottomBond.property))
  have classified := (M).eq_or_serialPortsAt_of_sameMaximalOvSegment hp ha
    (p := top.val) (q := bottom.val) ports.2.2.2.2.2.1 sameOriginal
  rcases classified with equal | ⟨kind, serial⟩
  · have sides := congrArg (M).portSide equal
    rw [ports.2.2.2.1, ports.2.2.2.2.1] at sides
    cases sides
  · have pair := generalCutIncidence_serialPair_of_original_ports hp ha selection
      top.val bottom.val serial
    have cutKind : (Whole).atomKind ((M).portAtom top.val) = .O := kind
    have same : (Whole).SameMaximalOvSegment ((Whole).portEdge top.val)
        ((Whole).portEdge bottom.val) := by
      rcases pair with forward | backward
      · exact (Whole).sameMaximalOvSegment_of_serialAt_oAtom cutKind forward
      · exact (Whole).sameMaximalOvSegment_symm
          ((Whole).sameMaximalOvSegment_of_serialAt_oAtom cutKind backward)
    rw [ports.2.1, ports.2.2.1] at same
    exact same

/-- Every original affected bond allocated to the actual fixed output is
a free STAR with a specified newly created fixed partner in its own class.
No output-class, source-support or phase-alignment premise is supplied. -/
theorem fixed_side_bond_has_created_copy
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    let star := starBlocksOutputEquiv data wf selection false (Sum.inr ⟨edgeClass, bond⟩)
    (Out).edgeForm star.val = .nonemptyEnd .free ∧
      ∃ copy : AffectedFixedCopy hp ha selection edgeClass,
        (Out).SameMaximalOvSegment star.val
          (createdFixedOutput data wf selection edgeClass copy).val := by
  let localEdge := affectedBondNonfixedEquiv hp ha selection edgeClass bond.val
  let whole := generalCutStarNamedEquiv hp ha selection
    ⟨Sum.inr ⟨edgeClass, localEdge.val⟩, localEdge.property⟩
  let star := starBlocksOutputEquiv data wf selection false (Sum.inr ⟨edgeClass, bond⟩)
  have source : generalCutStarEdgeEquiv hp ha selection whole =
      originalStarBlockEquiv hp selection (Sum.inr ⟨edgeClass, bond.val⟩) := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_affected_original hp ha selection edgeClass bond.val
  have allocation := bond.property
  rw [originalStarSide_eq_actual, ← source, Equiv.symm_apply_apply] at allocation
  have notFree : ¬ GeneralCutEdgeFree data wf selection whole.val := of_decide_eq_false allocation
  obtain ⟨internal, localEq⟩ := nonfixed_not_free_is_internal
    data wf selection edgeClass localEdge notFree
  have wholeEq : whole.val = internalFreeEdge data wf selection ⟨edgeClass, internal⟩ := by
    change generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge.val⟩) = _
    rw [localEq]
    rfl
  have starWhole : (generalCutOutputEdgeEquiv data wf selection false star.val).val = whole.val := by
    have same := (outputOriginalStar_bond data wf selection false edgeClass bond).trans source.symm
    change generalCutStarEdgeEquiv hp ha selection
      (generalCutOutputStarSumEquiv data wf selection (Sum.inr star)) =
        generalCutStarEdgeEquiv hp ha selection whole at same
    exact congrArg Subtype.val ((generalCutStarEdgeEquiv hp ha selection).injective same)
  let copy : AffectedFixedCopy hp ha selection edgeClass :=
    ⟨internal.val, internal.property.2.2⟩
  let fixed := createdFixedOutput data wf selection edgeClass copy
  have fixedWhole : (generalCutOutputEdgeEquiv data wf selection false fixed.val).val =
      (internalFixedCopy data wf selection ⟨edgeClass, internal⟩).val := by
    have read := congrArg Subtype.val (createdFixedOutput_whole data wf selection edgeClass copy)
    exact read
  constructor
  · change (Out).edgeForm star.val = _
    rw [← generalCutOutputEdgeEquiv_edgeForm, starWhole, wholeEq]
    exact (internal_pair_original_ports data wf selection edgeClass internal).1
  · refine ⟨copy, ?_⟩
    let r := generalCutOutputRealization data wf selection false
    have same : (Whole).SameMaximalOvSegment
        (r.edgeEquiv.symm star.val).val (r.edgeEquiv.symm fixed.val).val := by
      change (Whole).SameMaximalOvSegment
        (generalCutOutputEdgeEquiv data wf selection false star.val).val
        (generalCutOutputEdgeEquiv data wf selection false fixed.val).val
      rw [starWhole, wholeEq, fixedWhole]
      exact internal_free_same_class_copy data wf selection edgeClass internal
    have mapped := r.sameMaximalOvSegment_map (r.edgeEquiv.symm star.val).property
      (r.edgeEquiv.symm fixed.val).property same
    change (Out).SameMaximalOvSegment
      (r.edgeEquiv (r.edgeEquiv.symm star.val))
      (r.edgeEquiv (r.edgeEquiv.symm fixed.val)) at mapped
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at mapped
    exact mapped

end

end Boltzmann.Molecule.ActualCutCopyStarCoverage
