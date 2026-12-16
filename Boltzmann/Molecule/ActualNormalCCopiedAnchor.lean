module

public import Boltzmann.Molecule.ActualNormalCNativeState
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.Definition83GeneralCutRegular
public import Boltzmann.Molecule.Cutting.Prop125Choice3
public import Boltzmann.Molecule.ActualMixedTwoNativeInsertion

/-!
# The copied first bottom is the actual free top anchor on its own source

The actual copied coordinate reads the selected-minimum down edge. If this
minimum is internal, its top and down edges are one genuine O-serial pair
in the SAME free child. If it is the lowest endpoint, the implemented
anchor already is the actual top boundary. The free child's own regular
contact source therefore identifies the copied coordinate and its true
top endpoint. No ambient AE transfer or normalization premise is used.

The finite proof keeps the actual co-singleton cut and its complete edge
carriers. Empty components are untouched. This is the missing density
alignment for the native one-fixed-bottom angular kernel, not an arbitrary
fixed-fiber theorem or a replacement source law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCCopiedAnchor

open Classical MeasureTheory
open Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutArity
open GeneralCutLinePath GeneralCutAnchors GeneralCutFixedData OriginalPortBridge
open OriginalCutIncidence GeneralCutRegular GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutAnchoredIntegral
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCIncomingReaders
open ActualNormalCFreeRawAngular ActualNormalCNativeState TerminalFixedLine
open ActualNormalCBottomAngular ActualNormalCFixedReadback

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

private theorem middle_kind_serial
    (edgeClass : AffectedOriginalClass hp S)
    (index : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1))
    (positive : 0 < index.val)
    (below : index.val < (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length) :
    let segment := canonicalOriginalSegment hp edgeClass.val
    let top := (orderedOriginalBondPortEquiv hp segment (Incidence.topPort index positive)).val
    let bottom := (orderedOriginalBondPortEquiv hp segment (Incidence.bottomPort index below)).val
    (M).atomKind ((M).portAtom top) = .O ∧ (M).SerialPortsAt top bottom := by
  dsimp only
  let segment := canonicalOriginalSegment hp edgeClass.val
  let top := orderedOriginalBondPortEquiv hp segment (Incidence.topPort index positive)
  let bottom := orderedOriginalBondPortEquiv hp segment (Incidence.bottomPort index below)
  have atom : (M).portAtom top.val = (M).portAtom bottom.val := by
    rw [orderedOriginalBondPortEquiv_atom hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass),
      orderedOriginalBondPortEquiv_atom hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass)]
    rfl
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

private theorem anchor_same_top
    (edgeClass : AffectedOriginalClass hp S)
    (omitted : (0 : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1)) ∉
      affectedSelectedIndices hp ha S edgeClass) :
    (Free).SameMaximalOvSegment
      (generalCutAnchorFreeStar source wf S edgeClass).val
      ((freePath).lineEnds.topEndOf
        ((Free).lineOfEdge (generalCutAnchorFreeStar source wf S edgeClass).val)).val := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let A := affectedSelectedIndices hp ha S edgeClass
  let nonempty := affectedSelectedIndices_nonempty hp ha S edgeClass
  let index := affectedHighestSelected hp ha S edgeClass
  have positive : 0 < index.val := by
    have selected := affectedHighestSelected_mem hp ha S edgeClass
    by_contra notPositive
    have zero : index = 0 := Fin.ext (by change index.val = 0; omega)
    exact omitted (zero ▸ selected)
  let ordered := Incidence.topPort index positive
  let old := (orderedOriginalBondPortEquiv hp segment ordered).val
  have selected : (M).portAtom old ∈ S := by
    rw [orderedOriginalBondPortEquiv_atom hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass)]
    exact (mem_originalSelectedIndices hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) S index).mp
      (affectedHighestSelected_mem hp ha S edgeClass)
  let port := (generalCutOutputPortEquiv source wf S true).symm
    ⟨old, decide_eq_true selected⟩
  have original : (generalCutOutputPortEquiv source wf S true port).val = old :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let boundary := (Free).portEdge port
  have boundaryRead : (generalCutOutputEdgeEquiv source wf S true boundary).val =
      generalCutEdgeNaming hp ha S
        (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inl ⟨(), positive⟩))⟩) := by
    rw [output_port_edge_read, original]
    exact (ordered_port_read source wf site edgeClass ordered).trans
      (congrArg (fun output => generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, output⟩))
        (Incidence.portEdge_anchor_top A nonempty positive))
  have boundaryForm : (Free).edgeForm boundary = .nonemptyEnd .free := by
    rw [← generalCutOutputEdgeEquiv_edgeForm, boundaryRead]
    exact generalCutRaw_edgeForm_named hp ha S _
  have boundarySide : (Free).portSide port = .top := by
    rw [output_port_side_read, original]
    exact orderedOriginalBondPortEquiv_side hp segment ordered
  have boundaryTop : (Free).IsTopEnd boundary :=
    ((Free).isEndOnSide_iff .top boundary).mpr
      ⟨((Free).mem_endEdges boundary).mpr (Or.inl boundaryForm),
        Or.inr ⟨port, ((Free).mem_portsOfEdge boundary port).mpr rfl, boundarySide⟩⟩
  have anchorRead : (generalCutOutputEdgeEquiv source wf S true
      (generalCutAnchorFreeStar source wf S edgeClass).val).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inl
        (affectedAnchorOutput hp ha S edgeClass)⟩) :=
    congrArg Subtype.val (generalCutAnchorFreeStar_whole source wf S edgeClass)
  have same : (Free).SameMaximalOvSegment
      (generalCutAnchorFreeStar source wf S edgeClass).val boundary := by
    by_cases down : index.val < (bondEdgesHighToLow segment).length
    · let bottom := (orderedOriginalBondPortEquiv hp segment (Incidence.bottomPort index down)).val
      have middle := middle_kind_serial source wf site edgeClass index positive down
      have serial := generalCutIncidence_serialPair_of_original_ports hp ha S old bottom middle.2
      have wholeSame : (Whole).SameMaximalOvSegment ((Whole).portEdge bottom) ((Whole).portEdge old) := by
        rcases serial with forward | backward
        · exact (Whole).sameMaximalOvSegment_symm
            ((Whole).sameMaximalOvSegment_of_serialAt_oAtom middle.1 forward)
        · exact (Whole).sameMaximalOvSegment_of_serialAt_oAtom middle.1 backward
      have bottomRead : (Whole).portEdge bottom =
          generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inl
            (affectedAnchorOutput hp ha S edgeClass)⟩) := by
        rw [ordered_port_read, Incidence.portEdge_selected_bottom _ _ index
          (affectedHighestSelected_mem hp ha S edgeClass)]
        unfold affectedAnchorOutput
        dsimp only [index, segment] at down
        rw [dite_eq_left down]
      have oldRead := (output_port_edge_read source wf site true port).trans
        (congrArg (Whole).portEdge original)
      let r := generalCutOutputRealization source wf S true
      have whole : (Whole).SameMaximalOvSegment
          (r.edgeEquiv.symm (generalCutAnchorFreeStar source wf S edgeClass).val).val
          (r.edgeEquiv.symm boundary).val := by
        change (Whole).SameMaximalOvSegment
          (generalCutOutputEdgeEquiv source wf S true _).val
          (generalCutOutputEdgeEquiv source wf S true _).val
        rw [anchorRead, oldRead, ← bottomRead]
        exact wholeSame
      have mapped := r.sameMaximalOvSegment_map
        (r.edgeEquiv.symm (generalCutAnchorFreeStar source wf S edgeClass).val).property
        (r.edgeEquiv.symm boundary).property whole
      change (Free).SameMaximalOvSegment
        (r.edgeEquiv (r.edgeEquiv.symm (generalCutAnchorFreeStar source wf S edgeClass).val))
        (r.edgeEquiv (r.edgeEquiv.symm boundary)) at mapped
      simpa only [Equiv.apply_symm_apply] using mapped
    · have equal : (generalCutAnchorFreeStar source wf S edgeClass).val = boundary := by
        apply (generalCutOutputEdgeEquiv source wf S true).injective
        apply Subtype.ext
        rw [anchorRead, boundaryRead]
        unfold affectedAnchorOutput
        dsimp only [index, segment] at down
        rw [dite_eq_right down]
      exact equal ▸ (Free).sameMaximalOvSegment_refl boundary
  have topRead : boundary = ((freePath).lineEnds.topEndOf ((Free).lineOfEdge boundary)).val :=
    congrArg Subtype.val ((freePath).lineEnds.topEndOf_lineOfEdge ⟨boundary, boundaryTop⟩).symm
  rw [(Free).lineOfEdge_eq_of_sameMaximalOvSegment same]
  rw [← topRead]
  exact same

private theorem native_first_original
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom) :
    (generalCutOutputPortEquiv source wf S false
      (nativePresentations source wf site full kind shape presentations atom).bottomFirst).val =
      (sitePresentation source wf site full kind shape).bottomFirst := by
  let P := chosenPresentations source wf site full kind shape presentations
  let original := (generalCutOutputAtomEquiv source wf S false atom).val
  let restriction := generalCutOutputRealization source wf S false
  have direct := restriction.targetAtomBranchPresentation_source_direct
    (generalCutOriginalBranchPresentation hp ha S (P original))
  have read := direct.1
  change (generalCutOutputPortEquiv source wf S false
      (nativePresentations source wf site full kind shape presentations atom).bottomFirst).val =
    (P original).bottomFirst at read
  have atSite := congrArg (fun a : (M).Atom => (P a).bottomFirst)
    (fixedAtom_original source wf site atom)
  exact read.trans (atSite.trans (congrArg
    RawIncidence.Definition73AtomBranchPresentation.bottomFirst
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
      (M).portAtom port = (atomBondCountIndexEquiv hp ha segment
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) copy.val).val ∧
      (M).portAtom port ∉ S ∧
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
  have orderedAtom : ordered.val.1 = copy.val :=
    (EdgeFormData.fixedCopy_orientation A nonempty copy).2.2.1
  have atomRead : (M).portAtom original.val =
      (atomBondCountIndexEquiv hp ha segment
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) copy.val).val := by
    rw [orderedOriginalBondPortEquiv_atom hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass), orderedAtom]
  have omitted : (M).portAtom original.val ∉ S := by
    rw [atomRead]
    intro member
    exact copy.property ((mem_originalSelectedIndices hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) S copy.val).mpr member)
  have sideRead : (M).portSide original.val =
      if copy.val.val < (bondEdgesHighToLow segment).length then .bottom else .top := by
    rw [orderedOriginalBondPortEquiv_side]
    exact (EdgeFormData.fixedCopy_orientation A nonempty copy).2.2.2
  exact ⟨incident, atomRead, omitted, sideRead⟩

private theorem first_copy_geometry
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (atom : (Fixed).Atom)
    (edgeClass : AffectedOriginalClass hp S)
    (copy : AffectedFixedCopy hp ha S edgeClass)
    (named : (generalCutOutputEdgeEquiv source wf S false
      ((Fixed).portEdge (nativePresentations source wf site full kind shape presentations atom).bottomFirst)).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr copy⟩)) :
    copy.val = 0 ∧
      (Free).lineOfEdge (generalCutAnchorFreeStar source wf S edgeClass).val =
        firstFreeLine source wf site full kind shape := by
  let p := nativePresentations source wf site full kind shape presentations atom
  let segment := canonicalOriginalSegment hp edgeClass.val
  let A := affectedSelectedIndices hp ha S edgeClass
  let nonempty := affectedSelectedIndices_nonempty hp ha S edgeClass
  let old := (generalCutOutputPortEquiv source wf S false p.bottomFirst).val
  let port := (orderedOriginalBondPortEquiv hp segment (Incidence.fixedCopyPort A nonempty copy)).val
  have facts := copy_original_port source wf site edgeClass copy
  have oldRead : (Whole).portEdge old = generalCutEdgeNaming hp ha S
      (Sum.inr ⟨edgeClass, Sum.inr copy⟩) :=
    (output_port_edge_read source wf site false p.bottomFirst).symm.trans named
  have form : (Whole).edgeForm (generalCutEdgeNaming hp ha S
      (Sum.inr ⟨edgeClass, Sum.inr copy⟩)) = .nonemptyEnd .fixed := by
    exact generalCutRaw_edgeForm_named hp ha S _
  have ports : port = old := (Whole).nonemptyEnd_unique_port
    (generalCutData_wellFormed source wf S).linePathWellFormed form facts.1 oldRead
  have side : (M).portSide port = .bottom := by
    rw [ports, ← output_port_side_read source wf site false p.bottomFirst]
    exact (((Fixed).mem_bottomPortsAt atom p.bottomFirst).mp p.bottomFirst_mem).2
  have below : copy.val.val < (bondEdgesHighToLow segment).length := by
    by_contra notBelow
    have impossible := facts.2.2.2.trans (ite_eq_right notBelow)
    rw [side] at impossible
    cases impossible
  have atSite : (M).portAtom port = site := by
    have omitted := facts.2.2.1
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using omitted
  have zero : copy.val = 0 := by
    apply Fin.ext
    change copy.val.val = 0
    by_contra notZero
    have positive : 0 < copy.val.val := by omega
    have middle := middle_kind_serial source wf site edgeClass copy.val positive below
    have sameAtom : (M).portAtom
        (orderedOriginalBondPortEquiv hp segment (Incidence.topPort copy.val positive)).val =
          (M).portAtom port := by
      rw [orderedOriginalBondPortEquiv_atom hp ha segment
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass)]
      exact facts.2.1.symm
    have wrong : (M).atomKind site = .O := by
      have isO := middle.1
      rw [sameAtom, atSite] at isO
      exact isO
    rw [kind] at wrong
    cases wrong
  refine ⟨zero, ?_⟩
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
  have fixedOwner : outputOldLine source wf S false ((Fixed).lineOfEdge ((Fixed).portEdge p.bottomFirst)) =
      (M).lineOfEdge ((M).portEdge (sitePresentation source wf site full kind shape).bottomFirst) := by
    rw [outputOldLine_port]
    change (M).lineOfEdge ((M).portEdge
      (generalCutOutputPortEquiv source wf S false p.bottomFirst).val) = _
    rw [native_first_original]
  rw [outputOldLine_lineOfEdge] at fixedOwner
  change (generalCutRaw hp ha S).lineOfEdge
    (generalCutOutputEdgeEquiv source wf S false ((Fixed).portEdge p.bottomFirst)).val = _ at fixedOwner
  rw [named, generalCutRaw_lineOfEdge_named] at fixedOwner
  exact fixedOwner

/-- Genuine regular-contact support of the actual FREE child supplies the
only phase equation used here. The actual copied tuple and raw top tuple
are read on the SAME state and the SAME complete actual edge carrier. -/
theorem copied_first_anchor_of_free_regular
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (regular : ∀ atom, state ∈ (freePresentations source wf site
      (chosenPresentations source wf site full kind shape presentations) atom).definition73RegularContactStateSet epsilon)
    (atom : (Fixed).Atom) :
    copiedBottom source wf site full state
        (firstFixedBottom source wf site full kind shape schedule last presentations atom) =
      rawAnchor source wf site full kind shape state := by
  let first := firstFixedBottom source wf site full kind shape schedule last presentations atom
  let edge : Definition73FixedEdge (Fixed) := ⟨first.1.val, first.property⟩
  obtain ⟨edgeClass, copy, named, read⟩ :=
    ReviewerP814MixedTwoNativeInsertion.anchored_full_fixed_output_edge_reads_free_anchor
      source wf full S d (definition73RestrictStarPhase d (Free) state.1, state.2) edge
  have namedValue : (generalCutOutputEdgeEquiv source wf S false first.1.val).val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr copy⟩) := by
    have inverse := congrArg (generalCutFixedEdgeEquiv hp ha S).symm named
    rw [Equiv.symm_apply_apply] at inverse
    exact (congrArg Subtype.val inverse).trans
      (generalCutFixedEdgeEquiv_symm_new_val hp ha S edgeClass copy)
  have geometry := first_copy_geometry source wf site full kind shape presentations atom
    edgeClass copy namedValue
  have omitted : (0 : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1)) ∉
      affectedSelectedIndices hp ha S edgeClass := geometry.1 ▸ copy.property
  have same := anchor_same_top source wf site edgeClass omitted
  rw [geometry.2] at same
  have phase := (freePath).definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    (freePresentations source wf site (chosenPresentations source wf site full kind shape presentations))
    epsilon state regular same
  exact read.trans phase

/-- One event of the actual FREE scheduled regular joint measure aligns
the copied first anchor for every retained fixed atom. This is not an AE
fact transferred from ambient volume or from a flux-weighted measure. -/
theorem ae_freeSource_copied_first_anchor
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure (d := d)
        (freePresentations source wf site
          (chosenPresentations source wf site full kind shape presentations)) epsilon,
      ∀ atom : (Fixed).Atom,
        copiedBottom source wf site full state
            (firstFixedBottom source wf site full kind shape schedule last presentations atom) =
          rawAnchor source wf site full kind shape state := by
  filter_upwards [(freeSchedule source wf site schedule).ae_definition73ScheduledRegularJointMeasure_contact
    freePath (freePresentations source wf site
      (chosenPresentations source wf site full kind shape presentations)) epsilon] with state regular
  exact fun atom => copied_first_anchor_of_free_regular source wf site full kind shape schedule last
    presentations epsilon state regular atom

end

end Boltzmann.Molecule.ActualNormalCCopiedAnchor
