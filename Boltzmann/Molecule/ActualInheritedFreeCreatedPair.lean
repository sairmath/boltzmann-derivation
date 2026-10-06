module

public import Boltzmann.Molecule.ActualCutCreatedSimplePair
public import Boltzmann.Molecule.ActualRetainedSimplePair

/-!
# An inherited FREE endpoint has its own actual created fixed partner

Locked paper, Definitions 8.3(2b) and 8.12, printed pages 68--73.
An original nonempty FREE end is never replaced. If its original maximal
ov-class is affected and this end is allocated to the fixed output, its
unselected incident atom receives an actual new fixed copy of that SAME
class. The copy's existing literal original bond port proves the O-kind
and serial pair, using same-atom/same-class classification and free != bond.
No source regularity, supplied serial partner, O-kind, output-class or
alignment premise is added. The conclusion names the inherited FREE label
through the existing exact output/original STAR equivalence.

This is geometry for the selected-spine non-owner coverage induction.
No singular measure, support, phase equality or full P8.18 is asserted.
Uncompiled draft released to ROOT, which owns the sole compiler.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualInheritedFreeCreatedPair

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData GeneralCutFixedData GeneralCutAnchors GeneralCutInheritedEnds
open OriginalPortBridge OriginalCutIncidence GeneralCutRegular OriginalVectorChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open ActualCutStarVectorSplit ActualCreatedFixedOrigin GeneralCutOutputRegular

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf selection false)

private theorem omitted_free_port_has_created_pair
    (edgeClass : AffectedOriginalClass hp selection) (port : (M).Port)
    (freeForm : (M).edgeForm ((M).portEdge port) = .nonemptyEnd .free)
    (sameClass : (M).SameMaximalOvSegment
      (canonicalOriginalSegment hp edgeClass.val).firstEdge ((M).portEdge port))
    (omitted : (M).portAtom port ∉ selection) :
    ∃ copy : AffectedFixedCopy hp ha selection edgeClass,
      (M).atomKind ((M).portAtom port) = .O ∧
      (Whole).SerialPairAt ((M).portAtom port)
        (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, Sum.inr copy⟩))
        ((Whole).portEdge port) := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  have incident : (M).portAtom port ∈ (M).segmentAtoms segment.firstEdge :=
    ((M).mem_segmentAtoms _ _).mpr ⟨port, rfl, sameClass⟩
  let original : OriginalAtom segment := ⟨(M).portAtom port, incident⟩
  let coordinates := atomBondCountIndexEquiv hp ha segment
    (canonicalOriginalSegment_isMaximal hp edgeClass.val)
    (affectedClass_atoms_nonempty hp selection edgeClass)
  let index := coordinates.symm original
  have indexRead : (coordinates index).val = (M).portAtom port :=
    congrArg Subtype.val (coordinates.apply_symm_apply original)
  have notSelected : index ∉ affectedSelectedIndices hp ha selection edgeClass := by
    intro selected
    have member := (mem_originalSelectedIndices hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) selection index).mp selected
    change (coordinates index).val ∈ selection at member
    rw [indexRead] at member
    exact omitted member
  let copy : AffectedFixedCopy hp ha selection edgeClass := ⟨index, notSelected⟩
  let localPort := orderedOriginalBondPortEquiv hp segment
    (Incidence.fixedCopyPort (affectedSelectedIndices hp ha selection edgeClass)
      (affectedSelectedIndices_nonempty hp ha selection edgeClass) copy)
  have localAtom : (M).portAtom localPort.val = (M).portAtom port := by
    change (M).portAtom (orderedOriginalBondPortEquiv hp segment
      (Incidence.fixedCopyPort (affectedSelectedIndices hp ha selection edgeClass)
        (affectedSelectedIndices_nonempty hp ha selection edgeClass) copy)).val = _
    rw [orderedOriginalBondPortEquiv_atom hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass)]
    change (coordinates (Incidence.portAtom
      (Incidence.fixedCopyPort (affectedSelectedIndices hp ha selection edgeClass)
        (affectedSelectedIndices_nonempty hp ha selection edgeClass) copy))).val = _
    rw [(EdgeFormData.fixedCopy_orientation
      (affectedSelectedIndices hp ha selection edgeClass)
      (affectedSelectedIndices_nonempty hp ha selection edgeClass) copy).2.2.1]
    exact indexRead
  have localRead : affectedClassPortEdge hp ha selection edgeClass localPort = Sum.inr copy :=
    (originalBondCutPortEdge_eq_fixed_iff hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) selection
      (affectedClass_selected_nonempty hp selection edgeClass) copy localPort).mpr rfl
  have wholeRead : (Whole).portEdge localPort.val =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, Sum.inr copy⟩) := by
    change (generalCutRaw hp ha selection).portEdge localPort.val = _
    rw [generalCutRaw_portEdge_affected hp ha selection ⟨edgeClass, localPort⟩,
      localRead]
  obtain ⟨bond, edgeRead⟩ := localPort.property
  have bondMember : (M).portEdge localPort.val ∈ segment.edges := by
    rw [edgeRead]
    exact (mem_bondsInSegment segment bond.val).mp bond.property
  have pairedClass : (M).SameMaximalOvSegment
      ((M).portEdge port) ((M).portEdge localPort.val) :=
    (M).sameMaximalOvSegment_trans ((M).sameMaximalOvSegment_symm sameClass)
      (segment.sameMaximalOvSegment_firstEdge_of_mem bondMember)
  rcases (M).eq_or_serialPortsAt_of_sameMaximalOvSegment hp ha
      localAtom.symm pairedClass with equal | ⟨kind, serial⟩
  · have impossible : (M).edgeForm ((M).portEdge port) = .bond := by
      rw [equal, edgeRead]
      exact bond.val.property
    rw [freeForm] at impossible
    cases impossible
  · have pair := generalCutIncidence_serialPair_of_original_ports hp ha selection
      port localPort.val serial
    change (Whole).SerialPairAt ((M).portAtom port)
      ((Whole).portEdge port) ((Whole).portEdge localPort.val) at pair
    rw [wholeRead] at pair
    exact ⟨copy, kind, RawIncidence.serialPairAt_symm pair⟩

/-- An actual inherited FREE STAR allocated to the fixed child acquires
its OWN genuine created fixed copy in one native O simple pair. The exact
inherited child label is constructed by the existing allocation equivalence,
not supplied as an alignment/pairing premise. -/
theorem fixed_side_inherited_free_has_created_simple_pair
    (edgeClass : AffectedOriginalClass hp selection)
    (free : {edge : (M).Edge // (M).edgeForm edge = .nonemptyEnd .free})
    (sameClass : (M).SameMaximalOvSegment
      (canonicalOriginalSegment hp edgeClass.val).firstEdge free.val)
    (allocation : OriginalStarSide data wf selection
      ⟨free.val, ((M).mem_starEdges _).mpr (Or.inr (Or.inl free.property))⟩ = false) :
    let original : Definition73StarEdge M :=
      ⟨free.val, ((M).mem_starEdges _).mpr (Or.inr (Or.inl free.property))⟩
    let child := (outputStarOriginalSubtypeEquiv data wf selection false).symm
      ⟨original, allocation⟩
    ∃ (copy : AffectedFixedCopy hp ha selection edgeClass) (atom : (Out).Atom),
      (Out).atomKind atom = .O ∧
      (Out).SimplePairAt atom (createdFixedOutput data wf selection edgeClass copy).val
        child.val ∧
      (Out).SameMaximalOvSegment
        (createdFixedOutput data wf selection edgeClass copy).val child.val ∧
      outputOriginalStar data wf selection false child = original := by
  let original : Definition73StarEdge M :=
    ⟨free.val, ((M).mem_starEdges _).mpr (Or.inr (Or.inl free.property))⟩
  let child := (outputStarOriginalSubtypeEquiv data wf selection false).symm
    ⟨original, allocation⟩
  have childOriginal : outputOriginalStar data wf selection false child = original :=
    congrArg Subtype.val
      ((outputStarOriginalSubtypeEquiv data wf selection false).apply_symm_apply
        ⟨original, allocation⟩)
  let freeEnd : ↥(data.incidence.endEdges) :=
    ⟨free.val, ((M).mem_endEdges _).mpr (Or.inl free.property)⟩
  let wholeFree := generalCutRetainedEnd hp ha selection freeEnd
  let untouched : OriginalUntouchedStar hp selection :=
    ⟨generalCutEndUntouched hp selection freeEnd, by
      change (M).edgeForm free.val ≠ .nonemptyEnd .fixed
      rw [free.property]
      intro impossible
      cases impossible⟩
  let wholeStar := generalCutStarNamedEquiv hp ha selection
    ⟨Sum.inl untouched.val, untouched.property⟩
  have wholeOriginal : generalCutStarEdgeEquiv hp ha selection wholeStar = original := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_untouched hp ha selection untouched.val untouched.property
  have childWhole : (generalCutOutputEdgeEquiv data wf selection false child.val).val =
      wholeFree := by
    have same := childOriginal.trans wholeOriginal.symm
    change generalCutStarEdgeEquiv hp ha selection
      (generalCutOutputStarSumEquiv data wf selection (Sum.inr child)) =
        generalCutStarEdgeEquiv hp ha selection wholeStar at same
    exact congrArg Subtype.val ((generalCutStarEdgeEquiv hp ha selection).injective same)
  have notFree : ¬ GeneralCutEdgeFree data wf selection wholeFree := by
    have actual := (generalCutOutputEdgeEquiv data wf selection false child.val).property
    change decide (GeneralCutEdgeFree data wf selection
      (generalCutOutputEdgeEquiv data wf selection false child.val).val) = false at actual
    rw [childWhole] at actual
    exact of_decide_eq_false actual
  obtain ⟨port, portEdge⟩ : ∃ port : (M).Port, (M).portEdge port = free.val := by
    obtain ⟨port, ports⟩ := Finset.card_eq_one.mp
      ((hp).nonemptyEndArity free.val .free free.property)
    refine ⟨port, ((M).mem_portsOfEdge free.val port).mp ?_⟩
    rw [ports]
    exact Finset.mem_singleton_self port
  have portWhole : (Whole).portEdge port = wholeFree :=
    (generalCutRetainedEnd_portEdge_iff hp ha selection freeEnd port).mpr portEdge
  have omitted : (M).portAtom port ∉ selection := by
    intro selected
    exact notFree ((generalCutEdgeFree_iff_of_port data wf selection
      wholeFree port portWhole).mpr selected)
  have originalFree : (M).edgeForm ((M).portEdge port) = .nonemptyEnd .free := by
    rw [portEdge]
    exact free.property
  have originalClass : (M).SameMaximalOvSegment
      (canonicalOriginalSegment hp edgeClass.val).firstEdge ((M).portEdge port) := by
    rw [portEdge]
    exact sameClass
  obtain ⟨copy, kind, wholePair⟩ := omitted_free_port_has_created_pair
    data wf selection edgeClass port originalFree originalClass omitted
  rw [portWhole] at wholePair
  let fixed := createdFixedOutput data wf selection edgeClass copy
  have fixedWhole : (generalCutOutputEdgeEquiv data wf selection false fixed.val).val =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, Sum.inr copy⟩) := by
    have readback := congrArg Subtype.val
      (createdFixedOutput_whole data wf selection edgeClass copy)
    rw [generalCutFixedEdgeEquiv_symm_new_val] at readback
    exact readback
  let r := generalCutOutputRealization data wf selection false
  let retainedAtom : ComponentRestrictionAtom (generalCutData data wf selection)
      (generalCutOutputComponents data wf selection false) :=
    ⟨(M).portAtom port, (generalCutOutput_atom_mem_iff data wf selection false _).mpr
      (decide_eq_false omitted)⟩
  have freeForm : (Out).edgeForm child.val = .nonemptyEnd .free := by
    rw [← generalCutOutputEdgeEquiv_edgeForm, childWhole]
    exact (generalCutRetainedEnd_form hp ha selection freeEnd).trans free.property
  have fixedForm : (Out).edgeForm fixed.val = .nonemptyEnd .fixed :=
    ((Out).mem_fixedEndEdges _).mp fixed.property
  have mappedPair : (Out).SerialPairAt (r.atomEquiv retainedAtom)
      (r.edgeEquiv (r.edgeEquiv.symm fixed.val))
      (r.edgeEquiv (r.edgeEquiv.symm child.val)) := by
    apply (componentRestriction_serialPairAt_iff r retainedAtom
      (r.edgeEquiv.symm fixed.val) (r.edgeEquiv.symm child.val)).mpr
    change (Whole).SerialPairAt ((M).portAtom port)
      (generalCutOutputEdgeEquiv data wf selection false fixed.val).val
      (generalCutOutputEdgeEquiv data wf selection false child.val).val
    rw [fixedWhole, childWhole]
    exact wholePair
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at mappedPair
  have childKind : (Out).atomKind (r.atomEquiv retainedAtom) = .O :=
    (r.atomKind_map retainedAtom).trans kind
  have childClass : (Out).SameMaximalOvSegment fixed.val child.val := by
    rcases mappedPair with forward | backward
    · exact (Out).sameMaximalOvSegment_of_serialAt_oAtom childKind forward
    · exact (Out).sameMaximalOvSegment_symm
        ((Out).sameMaximalOvSegment_of_serialAt_oAtom childKind backward)
  exact ⟨copy, r.atomEquiv retainedAtom, childKind,
    ⟨fixedForm, freeForm, mappedPair⟩, childClass, childOriginal⟩

end

end Boltzmann.Molecule.ActualInheritedFreeCreatedPair
