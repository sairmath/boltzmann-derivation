module

public import Boltzmann.Molecule.ActualCutCopyStarCoverage
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular

/-!
# Every actual fixed-side copied STAR has its literal O simple pair

Strengthen the already proved one-cut class coverage to the actual common
atom and serial pair. This supplies the retained-pair tree induction: the
free STAR and its newly created fixed end must travel together, not merely
have equal values at the moment of creation. The original labels, selection
and complete output carriers are unchanged. No global regularity or output
pairing hypothesis is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutCreatedSimplePair

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData GeneralCutFixedData GeneralCutAnchors
open OriginalPortBridge OriginalCutIncidence GeneralCutRegular
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualInternalCopyRoute ActualCreatedFixedOrigin ActualCutStarVectorSplit
open ActualCutCopyStarCoverage GeneralCutOutputRegular

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- The two named internal edges meet serially at the SAME omitted O atom.
The atom kind is derived from its original O-class ports. -/
theorem internal_simple_pair
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    ∃ atom : (M).Atom, (M).atomKind atom = .O ∧ atom ∉ selection ∧
      (Whole).SimplePairAt atom
        (internalFixedCopy data wf selection ⟨edgeClass, internal⟩).val
        (internalFreeEdge data wf selection ⟨edgeClass, internal⟩) := by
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
    change (Whole).SerialPairAt ((M).portAtom top.val)
      ((Whole).portEdge top.val) ((Whole).portEdge bottom.val) at pair
    rw [ports.2.1, ports.2.2.1] at pair
    refine ⟨(M).portAtom top.val, kind, ports.2.2.2.2.2.2, ?_, ports.1,
      RawIncidence.serialPairAt_symm pair⟩
    exact ((Whole).mem_fixedEndEdges _).mp
      (internalFixedCopy data wf selection ⟨edgeClass, internal⟩).property

/-- Every actual fixed-side affected STAR has its own actual newly created
fixed end in a literal O simple pair of the standalone output. This is the
geometric input to retained-simple-pair induction through later cuts. -/
theorem fixed_side_bond_has_created_simple_pair
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    let star := starBlocksOutputEquiv data wf selection false (Sum.inr ⟨edgeClass, bond⟩)
    ∃ (copy : AffectedFixedCopy hp ha selection edgeClass) (atom : (Out).Atom),
      (Out).atomKind atom = .O ∧
      (Out).SimplePairAt atom (createdFixedOutput data wf selection edgeClass copy).val
        star.val := by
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
      (internalFixedCopy data wf selection ⟨edgeClass, internal⟩).val :=
    congrArg Subtype.val (createdFixedOutput_whole data wf selection edgeClass copy)
  obtain ⟨atom, kind, omitted, wholePair⟩ :=
    internal_simple_pair data wf selection edgeClass internal
  let r := generalCutOutputRealization data wf selection false
  let retainedAtom : ComponentRestrictionAtom (generalCutData data wf selection)
      (generalCutOutputComponents data wf selection false) :=
    ⟨atom, (generalCutOutput_atom_mem_iff data wf selection false atom).mpr
      (decide_eq_false omitted)⟩
  have freeForm : (Out).edgeForm star.val = .nonemptyEnd .free := by
    rw [← generalCutOutputEdgeEquiv_edgeForm, starWhole, wholeEq]
    exact wholePair.2.1
  have fixedForm : (Out).edgeForm fixed.val = .nonemptyEnd .fixed :=
    ((Out).mem_fixedEndEdges _).mp fixed.property
  have mappedPair : (Out).SerialPairAt (r.atomEquiv retainedAtom)
      (r.edgeEquiv (r.edgeEquiv.symm fixed.val))
      (r.edgeEquiv (r.edgeEquiv.symm star.val)) := by
    apply (componentRestriction_serialPairAt_iff r retainedAtom
      (r.edgeEquiv.symm fixed.val) (r.edgeEquiv.symm star.val)).mpr
    change (Whole).SerialPairAt atom
      (generalCutOutputEdgeEquiv data wf selection false fixed.val).val
      (generalCutOutputEdgeEquiv data wf selection false star.val).val
    rw [fixedWhole, starWhole, wholeEq]
    exact wholePair.2.2
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at mappedPair
  exact ⟨copy, r.atomEquiv retainedAtom, (r.atomKind_map retainedAtom).trans kind,
    fixedForm, freeForm, mappedPair⟩

end

end Boltzmann.Molecule.ActualCutCreatedSimplePair
