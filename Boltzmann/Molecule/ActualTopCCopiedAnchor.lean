module

public import Boltzmann.Molecule.ActualTopCNativeGeometry
public import Boltzmann.Molecule.ActualTopCSourceAngular
public import Boltzmann.Molecule.ActualFreeChildClassPreservation
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.ActualMixedTwoNativeInsertion

/-!
# Actual copied top anchor on the own free regular source

The literal first fixed top is a final ordered fixed copy. The largest
selected downward port is the actual free bottom of its line. The existing
actual free-child class theorem connects that boundary to the actual copied
class anchor. Only regular contact of the SAME free source turns this finite
class relation into a phase equality. No weighted or ambient AE is transferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCCopiedAnchor

open Classical MeasureTheory Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutArity
open GeneralCutLinePath GeneralCutAnchors GeneralCutFixedData GeneralCutStarData
open OriginalPortBridge OriginalCutIncidence GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutAnchoredIntegral ActualCutStarVectorSplit
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCIncomingReaders
open ActualNormalCNativeState ActualNormalCBottomAngular ActualNormalCFixedReadback
open ActualTopCNativeGeometry RetainedFixedTopDisintegration TerminalFixedLine

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData source wf S)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freeWF" => generalCutOutputData_wellFormed source wf S true
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed freeWF

/-- Restriction of the EXISTING Definition 8.12 copied tuple to literal
fixed top ends, not a new choice of boundary values. -/
def copiedTop (full : source.IsFull) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) : FixedTopPhase d (Fixed) :=
  fun edge => copiedParameters source wf site full state ⟨edge.1.val, edge.property⟩

private theorem ordered_port_read
    (edgeClass : AffectedOriginalClass hp S)
    (port : Incidence.OrderedPort
      (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length) :
    (Whole).portEdge
        (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val) port).val =
      generalCutEdgeNaming hp ha S
        (Sum.inr ⟨edgeClass, Incidence.portEdge
          (affectedSelectedIndices hp ha S edgeClass)
          (affectedSelectedIndices_nonempty hp ha S edgeClass) port⟩) := by
  let original := orderedOriginalBondPortEquiv hp
    (canonicalOriginalSegment hp edgeClass.val) port
  change (generalCutRaw hp ha S).portEdge original.val = _
  rw [generalCutRaw_portEdge_affected hp ha S ⟨edgeClass, original⟩]
  apply congrArg (generalCutEdgeNaming hp ha S)
  apply congrArg Sum.inr
  apply congrArg (fun edge => Sigma.mk edgeClass edge)
  exact originalBondCutPortEdge_apply_ordered hp ha _
    (canonicalOriginalSegment_isMaximal hp edgeClass.val)
    (affectedClass_atoms_nonempty hp S edgeClass) S
    (affectedClass_selected_nonempty hp S edgeClass) port

private theorem output_port_edge_read (side : Bool)
    (port : (generalCutOutputData source wf S side).incidence.Port) :
    (generalCutOutputEdgeEquiv source wf S side
      ((generalCutOutputData source wf S side).incidence.portEdge port)).val =
      (Whole).portEdge (generalCutOutputPortEquiv source wf S side port).val := by
  let r := generalCutOutputRealization source wf S side
  have mapped := r.portEdge_map (r.portEquiv.symm port)
  rw [r.portEquiv.apply_symm_apply] at mapped
  exact (congrArg (fun edge => (r.edgeEquiv.symm edge).val) mapped).trans
    (congrArg Subtype.val (r.edgeEquiv.symm_apply_apply (r.portEquiv.symm port).edge))

private theorem output_port_side_read (side : Bool)
    (port : (generalCutOutputData source wf S side).incidence.Port) :
    (generalCutOutputData source wf S side).incidence.portSide port =
      (M).portSide (generalCutOutputPortEquiv source wf S side port).val := by
  let r := generalCutOutputRealization source wf S side
  have mapped := r.portSide_map (r.portEquiv.symm port)
  rw [r.portEquiv.apply_symm_apply] at mapped
  exact mapped

private theorem named_free_original_class
    (edgeClass : AffectedOriginalClass hp S)
    (child : Definition73StarEdge (Free))
    (output : AffectedNonfixedCutEdge hp ha S edgeClass)
    (named : (generalCutOutputEdgeEquiv source wf S true child.val).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, output.val⟩)) :
    let original := (outputStarOriginalSubtypeEquiv source wf S true child).val
    (M).edgeForm original.val = .bond ∧
      (M).maximalOvSegmentOf original.val = edgeClass.val := by
  let whole := generalCutOutputStarSumEquiv source wf S (Sum.inl child)
  let bond := (affectedBondNonfixedEquiv hp ha S edgeClass).symm output
  have wholeNamed : whole = generalCutStarNamedEquiv hp ha S
      ⟨Sum.inr ⟨edgeClass, output.val⟩, output.property⟩ := by
    apply Subtype.ext
    exact (generalCutOutputStarSumEquiv_inl_val source wf S child).trans named
  have read : (outputStarOriginalSubtypeEquiv source wf S true child).val.val =
      bond.val.val := by
    change (generalCutStarEdgeEquiv hp ha S whole).val = _
    rw [wholeNamed, generalCutStarEdgeEquiv_affected]
  dsimp only
  rw [read]
  refine ⟨bond.val.property, ?_⟩
  apply ((M).existsUnique_maximalOvSegment bond.val.val).unique
    ((M).mem_maximalOvSegmentOf bond.val.val)
  rw [← canonicalOriginalSegment_edges hp edgeClass.val]
  exact List.mem_toFinset.mpr ((mem_bondsInSegment _ _).mp bond.property)

private theorem named_free_same_class
    (edgeClass : AffectedOriginalClass hp S)
    (first second : Definition73StarEdge (Free))
    (firstOutput secondOutput : AffectedNonfixedCutEdge hp ha S edgeClass)
    (firstNamed : (generalCutOutputEdgeEquiv source wf S true first.val).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, firstOutput.val⟩))
    (secondNamed : (generalCutOutputEdgeEquiv source wf S true second.val).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, secondOutput.val⟩)) :
    (Free).SameMaximalOvSegment first.val second.val := by
  let e := outputStarOriginalSubtypeEquiv source wf S true
  have firstInfo := named_free_original_class source wf site edgeClass first firstOutput firstNamed
  have secondInfo := named_free_original_class source wf site edgeClass second secondOutput secondNamed
  have firstNonempty : (M).edgeForm (e first).val.val ≠ .emptyEnd := by
    rw [firstInfo.1]
    decide
  have secondNonempty : (M).edgeForm (e second).val.val ≠ .emptyEnd := by
    rw [secondInfo.1]
    decide
  have same : (M).SameMaximalOvSegment (e first).val.val (e second).val.val := by
    apply ((M).maximalOvSegmentEdges_eq_iff _ _).mp
    exact congrArg Subtype.val (firstInfo.2.trans secondInfo.2.symm)
  have result := ActualFreeChildClassPreservation.actual_free_child_same_class source wf S
    (e first).val (e second).val firstNonempty secondNonempty same
    (e first).property (e second).property
  have sameChild := result.2.2
  change (Free).SameMaximalOvSegment (e.symm (e first)).val (e.symm (e second)).val at sameChild
  simpa only [Equiv.symm_apply_apply] using sameChild

private theorem anchor_same_bottom
    (edgeClass : AffectedOriginalClass hp S)
    (omitted : Fin.last (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length ∉
      affectedSelectedIndices hp ha S edgeClass) :
    (Free).SameMaximalOvSegment
      (generalCutAnchorFreeStar source wf S edgeClass).val
      ((freePath).lineEnds.bottomEndOf
        ((Free).lineOfEdge (generalCutAnchorFreeStar source wf S edgeClass).val)).val := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let A := affectedSelectedIndices hp ha S edgeClass
  let nonempty := affectedSelectedIndices_nonempty hp ha S edgeClass
  let index := A.max' nonempty
  have selected : index ∈ A := Finset.max'_mem A nonempty
  have below : index.val < (bondEdgesHighToLow segment).length := by
    have bounded := index.isLt
    change index.val < (bondEdgesHighToLow segment).length + 1 at bounded
    by_contra notBelow
    have equal : index = Fin.last (bondEdgesHighToLow segment).length := by
      apply Fin.ext
      change index.val = (bondEdgesHighToLow segment).length
      omega
    exact omitted (equal ▸ selected)
  let down : SelectedDown A := ⟨index, selected, below⟩
  have noLater : ¬ (Arity.selectedBelow A index).Nonempty := by
    rintro ⟨other, member⟩
    have facts := Finset.mem_filter.mp member
    have upper : other ≤ index := Finset.le_max' A other facts.1
    change other.val ≤ index.val at upper
    omega
  have freeForm : Arity.selectedDownForm A down = .nonemptyEnd .free :=
    (Arity.selectedDownForm_free_iff A down).mpr noLater
  let ordered := Incidence.bottomPort index below
  let old := (orderedOriginalBondPortEquiv hp segment ordered).val
  have oldSelected : (M).portAtom old ∈ S := by
    rw [orderedOriginalBondPortEquiv_atom hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass)]
    exact (mem_originalSelectedIndices hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) S index).mp selected
  let port := (generalCutOutputPortEquiv source wf S true).symm
    ⟨old, decide_eq_true oldSelected⟩
  have original : (generalCutOutputPortEquiv source wf S true port).val = old :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let boundary := (Free).portEdge port
  have boundaryRead : (generalCutOutputEdgeEquiv source wf S true boundary).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inl (Sum.inl down)⟩) := by
    rw [output_port_edge_read, original]
    exact (ordered_port_read source wf site edgeClass ordered).trans
      (congrArg (fun output => generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, output⟩))
        (Incidence.portEdge_selected_bottom A nonempty index selected below))
  have boundaryForm : (Free).edgeForm boundary = .nonemptyEnd .free := by
    rw [← generalCutOutputEdgeEquiv_edgeForm, boundaryRead]
    change (generalCutRaw hp ha S).edgeForm
      (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inl (Sum.inl down)⟩)) = _
    rw [generalCutRaw_edgeForm_named]
    exact freeForm
  have boundarySide : (Free).portSide port = .bottom := by
    rw [output_port_side_read, original]
    exact orderedOriginalBondPortEquiv_side hp segment ordered
  have boundaryBottom : (Free).IsBottomEnd boundary :=
    ((Free).isEndOnSide_iff .bottom boundary).mpr
      ⟨((Free).mem_endEdges boundary).mpr (Or.inl boundaryForm),
        Or.inr ⟨port, ((Free).mem_portsOfEdge boundary port).mpr rfl, boundarySide⟩⟩
  let boundaryStar : Definition73StarEdge (Free) :=
    ⟨boundary, ((Free).mem_starEdges _).mpr (Or.inr (Or.inl boundaryForm))⟩
  let anchorOutput : AffectedNonfixedCutEdge hp ha S edgeClass :=
    ⟨Sum.inl (affectedAnchorOutput hp ha S edgeClass),
      orderedOutput_not_fixed _ _ (affectedAnchorOutput hp ha S edgeClass)⟩
  let boundaryOutput : AffectedNonfixedCutEdge hp ha S edgeClass :=
    ⟨Sum.inl (Sum.inl down), by
      change Arity.selectedDownForm A down ≠ .nonemptyEnd .fixed
      rw [freeForm]
      decide⟩
  have anchorRead : (generalCutOutputEdgeEquiv source wf S true
      (generalCutAnchorFreeStar source wf S edgeClass).val).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, anchorOutput.val⟩) :=
    congrArg Subtype.val (generalCutAnchorFreeStar_whole source wf S edgeClass)
  have same := named_free_same_class source wf site edgeClass
    (generalCutAnchorFreeStar source wf S edgeClass) boundaryStar
    anchorOutput boundaryOutput anchorRead boundaryRead
  have bottomRead : boundary =
      ((freePath).lineEnds.bottomEndOf ((Free).lineOfEdge boundary)).val :=
    congrArg Subtype.val
      ((freePath).lineEnds.bottomEndOf_lineOfEdge ⟨boundary, boundaryBottom⟩).symm
  rw [(Free).lineOfEdge_eq_of_sameMaximalOvSegment same, ← bottomRead]
  exact same

private theorem native_first_original
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom) :
    (generalCutOutputPortEquiv source wf S false
      (nativePresentations source wf site full kind shape presentations atom).topFirst).val =
      (sitePresentation source wf site full kind shape).topFirst := by
  let P := chosenPresentations source wf site full kind shape presentations
  let original := (generalCutOutputAtomEquiv source wf S false atom).val
  let restriction := generalCutOutputRealization source wf S false
  have direct := restriction.targetAtomBranchPresentation_source_direct
    (generalCutOriginalBranchPresentation hp ha S (P original))
  have read := direct.2.2.1
  change (generalCutOutputPortEquiv source wf S false
      (nativePresentations source wf site full kind shape presentations atom).topFirst).val =
    (P original).topFirst at read
  have atSite := congrArg (fun a : (M).Atom => (P a).topFirst)
    (fixedAtom_original source wf site atom)
  exact read.trans (atSite.trans (congrArg
    RawIncidence.Definition73AtomBranchPresentation.topFirst
      (chosenPresentations_site source wf site full kind shape presentations)))

private theorem copy_original_port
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
  let segment := canonicalOriginalSegment hp edgeClass.val
  let A := affectedSelectedIndices hp ha S edgeClass
  let nonempty := affectedSelectedIndices_nonempty hp ha S edgeClass
  let ordered := Incidence.fixedCopyPort A nonempty copy
  let original := orderedOriginalBondPortEquiv hp segment ordered
  have incident : (Whole).portEdge original.val = generalCutEdgeNaming hp ha S
      (Sum.inr ⟨edgeClass, Sum.inr copy⟩) :=
    (ordered_port_read source wf site edgeClass ordered).trans
      (congrArg (fun output => generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, output⟩))
        (Incidence.portEdge_fixedCopyPort A nonempty copy))
  refine ⟨incident, ?_⟩
  rw [orderedOriginalBondPortEquiv_side]
  exact (EdgeFormData.fixedCopy_orientation A nonempty copy).2.2.2

private theorem first_copy_geometry
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom)
    (edgeClass : AffectedOriginalClass hp S)
    (copy : AffectedFixedCopy hp ha S edgeClass)
    (named : (generalCutOutputEdgeEquiv source wf S false
      ((Fixed).portEdge (nativePresentations source wf site full kind shape presentations atom).topFirst)).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr copy⟩)) :
    copy.val = Fin.last (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length ∧
      (Free).lineOfEdge (generalCutAnchorFreeStar source wf S edgeClass).val =
        firstFreeLine source wf site full kind shape := by
  let p := nativePresentations source wf site full kind shape presentations atom
  let segment := canonicalOriginalSegment hp edgeClass.val
  let A := affectedSelectedIndices hp ha S edgeClass
  let nonempty := affectedSelectedIndices_nonempty hp ha S edgeClass
  let old := (generalCutOutputPortEquiv source wf S false p.topFirst).val
  let port := (orderedOriginalBondPortEquiv hp segment (Incidence.fixedCopyPort A nonempty copy)).val
  have facts := copy_original_port source wf site edgeClass copy
  have oldRead : (Whole).portEdge old = generalCutEdgeNaming hp ha S
      (Sum.inr ⟨edgeClass, Sum.inr copy⟩) :=
    (output_port_edge_read source wf site false p.topFirst).symm.trans named
  have form : (Whole).edgeForm (generalCutEdgeNaming hp ha S
      (Sum.inr ⟨edgeClass, Sum.inr copy⟩)) = .nonemptyEnd .fixed :=
    generalCutRaw_edgeForm_named hp ha S _
  have ports : port = old := (Whole).nonemptyEnd_unique_port
    (generalCutData_wellFormed source wf S).linePathWellFormed form facts.1 oldRead
  have side : (M).portSide port = .top := by
    rw [ports, ← output_port_side_read source wf site false p.topFirst]
    exact (((Fixed).mem_topPortsAt atom p.topFirst).mp p.topFirst_mem).2
  have notBelow : ¬ copy.val.val < (bondEdgesHighToLow segment).length := by
    intro below
    have impossible := facts.2.trans (ite_eq_left below)
    rw [side] at impossible
    cases impossible
  have finalIndex : copy.val = Fin.last (bondEdgesHighToLow segment).length := by
    apply Fin.ext
    have bound := copy.val.isLt
    change copy.val.val < (bondEdgesHighToLow segment).length + 1 at bound
    change copy.val.val = (bondEdgesHighToLow segment).length
    omega
  refine ⟨finalIndex, ?_⟩
  apply ActualNormalCLineInjective.outputOldLine_injective source wf site full kind shape
  have anchorRead : (generalCutOutputEdgeEquiv source wf S true
      (generalCutAnchorFreeStar source wf S edgeClass).val).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inl
        (affectedAnchorOutput hp ha S edgeClass)⟩) :=
    congrArg Subtype.val (generalCutAnchorFreeStar_whole source wf S edgeClass)
  have firstOwner := firstFreeLine_read source wf site full kind shape
  change outputOldLine source wf S true (firstFreeLine source wf site full kind shape) = _ at firstOwner
  rw [firstOwner, outputOldLine_lineOfEdge]
  change (generalCutRaw hp ha S).lineOfEdge
    (generalCutOutputEdgeEquiv source wf S true (generalCutAnchorFreeStar source wf S edgeClass).val).val = _
  rw [anchorRead, generalCutRaw_lineOfEdge_named]
  have fixedOwner : outputOldLine source wf S false ((Fixed).lineOfEdge ((Fixed).portEdge p.topFirst)) =
      (M).lineOfEdge ((M).portEdge (sitePresentation source wf site full kind shape).topFirst) := by
    rw [outputOldLine_port]
    change (M).lineOfEdge ((M).portEdge
      (generalCutOutputPortEquiv source wf S false p.topFirst).val) = _
    rw [native_first_original]
  rw [outputOldLine_lineOfEdge] at fixedOwner
  change (generalCutRaw hp ha S).lineOfEdge
    (generalCutOutputEdgeEquiv source wf S false ((Fixed).portEdge p.topFirst)).val = _ at fixedOwner
  rw [named, generalCutRaw_lineOfEdge_named] at fixedOwner
  exact fixedOwner.trans (sitePresentation source wf site full kind shape).first_serial.2.2.symm

private theorem rawAnchor_bottom {d : ℕ}
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    ActualTopCSourceAngular.rawAnchor source wf site full kind shape state =
      state.1 ((freePath).lineEnds.bottomEndOf (firstFreeLine source wf site full kind shape)).val := by
  let bottom := definition73BottomEndPhaseRestriction state.1
  let line := firstFreeLine source wf site full kind shape
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (Free).Line => PhasePoint d) (freePath).lineEnds.lineEquivBottomEnd.symm bottom
    ((freePath).lineEnds.lineEquivBottomEnd line)
  rw [Equiv.symm_apply_apply] at read
  exact read

/-- Pointwise on the actual FREE regular-contact set, not arbitrary raw
assignments: the copied first top equals the SAME free bottom anchor. -/
theorem copied_first_anchor_of_free_regular
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (regular : ∀ atom, state ∈ (freePresentations source wf site
      (chosenPresentations source wf site full kind shape presentations) atom).definition73RegularContactStateSet epsilon)
    (atom : (Fixed).Atom) :
    copiedTop source wf site full state
        (firstFixedTop source wf site full kind shape schedule first presentations atom) =
      ActualTopCSourceAngular.rawAnchor source wf site full kind shape state := by
  let fixed := firstFixedTop source wf site full kind shape schedule first presentations atom
  let edge : Definition73FixedEdge (Fixed) := ⟨fixed.1.val, fixed.property⟩
  obtain ⟨edgeClass, copy, named, read⟩ :=
    ReviewerP814MixedTwoNativeInsertion.anchored_full_fixed_output_edge_reads_free_anchor
      source wf full S d (definition73RestrictStarPhase d (Free) state.1, state.2) edge
  have namedValue : (generalCutOutputEdgeEquiv source wf S false fixed.1.val).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr copy⟩) := by
    have inverse := congrArg (generalCutFixedEdgeEquiv hp ha S).symm named
    rw [Equiv.symm_apply_apply] at inverse
    exact (congrArg Subtype.val inverse).trans
      (generalCutFixedEdgeEquiv_symm_new_val hp ha S edgeClass copy)
  have geometry := first_copy_geometry source wf site full kind shape presentations atom
    edgeClass copy namedValue
  have omitted : Fin.last (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length ∉
      affectedSelectedIndices hp ha S edgeClass := geometry.1 ▸ copy.property
  have same := anchor_same_bottom source wf site edgeClass omitted
  rw [geometry.2] at same
  have phase := (freePath).definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    (freePresentations source wf site (chosenPresentations source wf site full kind shape presentations))
    epsilon state regular same
  exact read.trans (phase.trans (rawAnchor_bottom source wf site full kind shape state).symm)

/-- The actual FREE scheduled source itself supplies the support event.
No ambient-volume or angular-weighted AE statement is used. -/
theorem ae_freeSource_copied_first_anchor
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure (d := d)
        (freePresentations source wf site
          (chosenPresentations source wf site full kind shape presentations)) epsilon,
      ∀ atom : (Fixed).Atom,
        copiedTop source wf site full state
            (firstFixedTop source wf site full kind shape schedule first presentations atom) =
          ActualTopCSourceAngular.rawAnchor source wf site full kind shape state := by
  filter_upwards [(freeSchedule source wf site schedule).ae_definition73ScheduledRegularJointMeasure_contact
    freePath (freePresentations source wf site
      (chosenPresentations source wf site full kind shape presentations)) epsilon] with state regular
  exact fun atom => copied_first_anchor_of_free_regular source wf site full kind shape schedule first
    presentations epsilon state regular atom

end

end Boltzmann.Molecule.ActualTopCCopiedAnchor
