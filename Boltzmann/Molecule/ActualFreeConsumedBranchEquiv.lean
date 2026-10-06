module

public import Boltzmann.Molecule.ActualNestedConsumedMask
public import Boltzmann.Molecule.Definition814ActualClassConditionalMeasure

/-!
# Literal inherited consumed rows in the actual free output


The mask is the ORIGINAL cut mask restricted through the genuine free atom
decoder. We do not apply another consumed mask to the child. Its selected
internal original neighbors keep their original Bool. The endpoint square
uses the actual selected-predecessor incidence, including the top boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFreeConsumedBranchEquiv

open Classical
open RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.OriginalPortBridge
open RawIncidence.OvSegment.OriginalCutIncidence
open RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.GeneralCutPhaseReader
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualMaskedBranchRemainder Definition812OrderedCut

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)

/-- Actual original internal rows whose atom is on the free side. -/
abbrev SelectedOriginalNeighbor
    (p : (M).Definition73AtomBranchPresentationFamily) :=
  {entry : AffectedNeighbor hp selection //
    (affectedNeighborCoordinate hp p selection entry).1 ∈ selection}

/-- The original mask pulled back through the literal free atom decoder. -/
abbrev InheritedFreeRow (p : (M).Definition73AtomBranchPresentationFamily) :=
  {row : (Free).Atom × Bool //
    ((generalCutOutputAtomEquiv data wf selection true row.1).val, row.2) ∈
      actualConsumedMask hp p selection}

private def freeCoordinate (p : (M).Definition73AtomBranchPresentationFamily)
    (entry : SelectedOriginalNeighbor data wf selection p) : (Free).Atom × Bool :=
  ((generalCutOutputAtomEquiv data wf selection true).symm
      ⟨(affectedNeighborCoordinate hp p selection entry.val).1,
        decide_eq_true entry.property⟩,
    (affectedNeighborCoordinate hp p selection entry.val).2)

private theorem freeCoordinate_original (p : (M).Definition73AtomBranchPresentationFamily)
    (entry : SelectedOriginalNeighbor data wf selection p) :
    ((generalCutOutputAtomEquiv data wf selection true
        (freeCoordinate data wf selection p entry).1).val,
      (freeCoordinate data wf selection p entry).2) =
        affectedNeighborCoordinate hp p selection entry.val := by
  simp only [freeCoordinate, Equiv.apply_symm_apply]

private theorem originalCoordinate_injective : Function.Injective
    (fun row : (Free).Atom × Bool =>
      ((generalCutOutputAtomEquiv data wf selection true row.1).val, row.2)) := by
  intro first second equal
  apply Prod.ext
  · exact (generalCutOutputAtomEquiv data wf selection true).injective
      (Subtype.ext (congrArg Prod.fst equal))
  · exact congrArg (fun pair : (M).Atom × Bool => pair.2) equal

/-- Exact selected ORIGINAL-neighbor/free-child-row correspondence. This
does not identify every O row of the child with a consumed row. -/
def selectedOriginalNeighborEquivFreeRows
    (p : (M).Definition73AtomBranchPresentationFamily) :
    SelectedOriginalNeighbor data wf selection p ≃ InheritedFreeRow data wf selection p :=
  Equiv.ofBijective (fun entry => ⟨freeCoordinate data wf selection p entry, by
    rw [freeCoordinate_original]
    exact (mem_actualConsumedMask hp p selection _).mpr ⟨entry.val, rfl⟩⟩) (by
      constructor
      · intro first second equal
        have decoded := congrArg
          (fun row : InheritedFreeRow data wf selection p =>
            ((generalCutOutputAtomEquiv data wf selection true row.val.1).val,
              row.val.2)) equal
        change ((generalCutOutputAtomEquiv data wf selection true
            (freeCoordinate data wf selection p first).1).val,
          (freeCoordinate data wf selection p first).2) =
            ((generalCutOutputAtomEquiv data wf selection true
              (freeCoordinate data wf selection p second).1).val,
              (freeCoordinate data wf selection p second).2) at decoded
        rw [freeCoordinate_original, freeCoordinate_original] at decoded
        exact Subtype.ext (affectedNeighborCoordinate_injective hp p selection decoded)
      · intro row
        obtain ⟨entry, same⟩ := (mem_actualConsumedMask hp p selection _).mp row.property
        have selected : (affectedNeighborCoordinate hp p selection entry).1 ∈ selection := by
          rw [same]
          exact of_decide_eq_true
            (generalCutOutputAtomEquiv data wf selection true row.val.1).property
        refine ⟨⟨entry, selected⟩, Subtype.ext ?_⟩
        apply originalCoordinate_injective data wf selection
        exact (freeCoordinate_original data wf selection p ⟨entry, selected⟩).trans same)

/-- The actual Bool and original atom remain unchanged by the equivalence. -/
theorem selectedOriginalNeighborEquivFreeRows_decode
    (p : (M).Definition73AtomBranchPresentationFamily)
    (entry : SelectedOriginalNeighbor data wf selection p) :
    let row := (selectedOriginalNeighborEquivFreeRows data wf selection p entry).val
    ((generalCutOutputAtomEquiv data wf selection true row.1).val, row.2) =
      affectedNeighborCoordinate hp p selection entry.val :=
  freeCoordinate_original data wf selection p entry

def internalIndex {N : RawIncidence} (segment : N.OvSegment)
    (index : Neighbor segment) : Fin ((bondEdgesHighToLow segment).length + 1) :=
  ⟨index.val + 1, by have := index.isLt; omega⟩

theorem neighbor_ports {N : RawIncidence} (path : N.LinePathWellFormed)
    (segment : N.OvSegment) (p : N.Definition73AtomBranchPresentationFamily)
    (index : Neighbor segment) :
    let i := internalIndex segment index
    let row := neighborCoordinate path p segment index
    (if row.2 then (p row.1).bottomSecond else (p row.1).bottomFirst) =
        (orderedOriginalBondPortEquiv path segment
          (Incidence.bottomPort i (by have := index.isLt; dsimp [i, internalIndex]; omega))).val ∧
      (if row.2 then (p row.1).topSecond else (p row.1).topFirst) =
        (orderedOriginalBondPortEquiv path segment
          (Incidence.topPort i (by dsimp [i, internalIndex]; omega))).val := by
  intro i row
  have spec := neighborCoordinate_spec path p segment index
  have bottomSide : N.portSide
      (if row.2 then (p row.1).bottomSecond else (p row.1).bottomFirst) = .bottom := by
    cases row.2
    · exact ((N.mem_bottomPortsAt _ _).mp (p row.1).bottomFirst_mem).2
    · exact ((N.mem_bottomPortsAt _ _).mp (p row.1).bottomSecond_mem).2
  have topSide : N.portSide
      (if row.2 then (p row.1).topSecond else (p row.1).topFirst) = .top := by
    cases row.2
    · exact ((N.mem_topPortsAt _ _).mp (p row.1).topFirst_mem).2
    · exact ((N.mem_topPortsAt _ _).mp (p row.1).topSecond_mem).2
  have bottomEdge := orderedOriginalBondPortEquiv_edge path segment
    (⟨index.val + 1, by have := index.isLt; omega⟩ : Fin (bondEdgesHighToLow segment).length)
    .bottom
  have topEdge := orderedOriginalBondPortEquiv_edge path segment
    (⟨index.val, by have := index.isLt; omega⟩ : Fin (bondEdgesHighToLow segment).length) .top
  have bottomOriginal : N.portEdge
      (if row.2 then (p row.1).bottomSecond else (p row.1).bottomFirst) =
        (lowerBond segment index).val.val := by
    have lower : branchBottomEdge p row = (lowerBond segment index).val.val := spec.2.1
    cases branch : row.2 <;>
      simpa only [branchBottomEdge, branch, Bool.false_eq_true, ite_false, ite_true] using lower
  have topOriginal : N.portEdge
      (if row.2 then (p row.1).topSecond else (p row.1).topFirst) =
        (upperBond segment index).val.val := by
    have upper : branchTopEdge p row = (upperBond segment index).val.val := spec.2.2
    cases branch : row.2 <;>
      simpa only [branchTopEdge, branch, Bool.false_eq_true, ite_false, ite_true] using upper
  constructor
  · apply path.eq_port_of_same_edge_on_side _ bottomSide
      (orderedOriginalBondPortEquiv_side path segment _)
    exact bottomOriginal.trans bottomEdge.symm
  · apply path.eq_port_of_same_edge_on_side _ topSide
      (orderedOriginalBondPortEquiv_side path segment _)
    exact topOriginal.trans topEdge.symm

private theorem selected_internal_index
    (p : (M).Definition73AtomBranchPresentationFamily)
    (entry : SelectedOriginalNeighbor data wf selection p) :
    internalIndex (canonicalOriginalSegment hp entry.val.1.val) entry.val.2 ∈
      affectedSelectedIndices hp ha selection entry.val.1 := by
  let segment := canonicalOriginalSegment hp entry.val.1.val
  let row := affectedNeighborCoordinate hp p selection entry.val
  have ports := neighbor_ports hp segment p entry.val.2
  have bottomAtom : (M).portAtom
      (if row.2 then (p row.1).bottomSecond else (p row.1).bottomFirst) = row.1 := by
    cases row.2
    · exact (((M).mem_bottomPortsAt _ _).mp (p row.1).bottomFirst_mem).1
    · exact (((M).mem_bottomPortsAt _ _).mp (p row.1).bottomSecond_mem).1
  have atomRead := congrArg (M).portAtom ports.1
  change (M).portAtom
      (if row.2 then (p row.1).bottomSecond else (p row.1).bottomFirst) =
    (M).portAtom (orderedOriginalBondPortEquiv hp segment
      (Incidence.bottomPort (internalIndex segment entry.val.2) _)).val at atomRead
  rw [bottomAtom, orderedOriginalBondPortEquiv_atom hp ha segment
    (canonicalOriginalSegment_isMaximal hp entry.val.1.val)
    (affectedClass_atoms_nonempty hp selection entry.val.1)] at atomRead
  apply (mem_originalSelectedIndices hp ha segment
    (canonicalOriginalSegment_isMaximal hp entry.val.1.val)
    (affectedClass_atoms_nonempty hp selection entry.val.1) selection _).mpr
  exact atomRead ▸ entry.property

/-- The genuine upper output of a selected internal row. At the selected
minimum it is the top boundary, not an invented selected predecessor. -/
def selectedUpperOutput {q : ℕ} (selected : Finset (Fin (q + 1)))
    (nonempty : selected.Nonempty) (i : Fin (q + 1))
    (member : i ∈ selected) (positive : 0 < i.val) : Output selected nonempty :=
  if atAnchor : i = anchor selected nonempty then
    Sum.inr (Sum.inl ⟨(), by simpa only [← atAnchor] using positive⟩)
  else Sum.inl ⟨Incidence.selectedPredecessor selected nonempty i member atAnchor,
    (Incidence.selectedPredecessor_mem_lt selected nonempty i member atAnchor).1,
    by have := (Incidence.selectedPredecessor_mem_lt selected nonempty i member atAnchor).2
       have := i.isLt
       omega⟩

private theorem selected_top_output {q : ℕ} (selected : Finset (Fin (q + 1)))
    (nonempty : selected.Nonempty) (i : Fin (q + 1))
    (member : i ∈ selected) (positive : 0 < i.val) :
    Incidence.portEdge selected nonempty (Incidence.topPort i positive) =
      Sum.inl (selectedUpperOutput selected nonempty i member positive) := by
  classical
  by_cases atAnchor : i = anchor selected nonempty
  · subst i
    rw [Incidence.portEdge_anchor_top]
    simp only [selectedUpperOutput, ↓reduceDIte]
  · rw [Incidence.portEdge_selected_top selected nonempty i member positive atAnchor]
    simp only [selectedUpperOutput, dite_eq_right atAnchor]

private theorem ordered_port_readback
    (c : AffectedOriginalClass hp selection)
    (port : Incidence.OrderedPort (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length) :
    (Whole).portEdge (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp c.val) port).val =
      generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨c, Incidence.portEdge (affectedSelectedIndices hp ha selection c)
          (affectedSelectedIndices_nonempty hp ha selection c) port⟩) := by
  change (generalCutRaw hp ha selection).portEdge _ = _
  rw [generalCutRaw_portEdge_affected hp ha selection
    ⟨c, orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp c.val) port⟩]
  apply congrArg (generalCutEdgeNaming hp ha selection)
  apply congrArg Sum.inr
  apply congrArg (fun edge => Sigma.mk c edge)
  exact originalBondCutPortEdge_apply_ordered hp ha _
    (canonicalOriginalSegment_isMaximal hp c.val)
    (affectedClass_atoms_nonempty hp selection c) selection
    (affectedClass_selected_nonempty hp selection c) port

/-- Endpoint square for EVERY inherited consumed free row, with its actual
selected-predecessor/top-boundary edge, not the old source top-bond label. -/
theorem free_row_named_endpoints
    (p : (M).Definition73AtomBranchPresentationFamily)
    (entry : SelectedOriginalNeighbor data wf selection p) :
    let c := entry.val.1
    let i := internalIndex (canonicalOriginalSegment hp c.val) entry.val.2
    let selected := affectedSelectedIndices hp ha selection c
    let nonempty := affectedSelectedIndices_nonempty hp ha selection c
    let member := selected_internal_index data wf selection p entry
    let positive : 0 < i.val := by dsimp [i, internalIndex]; omega
    let bounded : i.val < (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length :=
      by
        have bound : entry.val.2.val <
            (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length - 1 :=
          entry.val.2.isLt
        change entry.val.2.val + 1 < _
        omega
    let row := (selectedOriginalNeighborEquivFreeRows data wf selection p entry).val
    let pA := generalCutOutputBranchPresentationFamily data wf selection true
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    (generalCutOutputEdgeEquiv data wf selection true (branchBottomEdge pA row)).val =
        generalCutEdgeNaming hp ha selection
          (Sum.inr ⟨c, Sum.inl (Sum.inl ⟨i, member, bounded⟩)⟩) ∧
      (generalCutOutputEdgeEquiv data wf selection true (branchTopEdge pA row)).val =
        generalCutEdgeNaming hp ha selection
          (Sum.inr ⟨c, Sum.inl (selectedUpperOutput selected nonempty i member positive)⟩) := by
  intro c i selected nonempty member positive bounded row pA
  have readback := ActualNestedConsumedMask.restriction_branch_edges
    (generalCutOutputRealization data wf selection true)
    (generalCutOriginalBranchPresentationFamily hp ha selection p) row
  have decoded := selectedOriginalNeighborEquivFreeRows_decode data wf selection p entry
  have ports := neighbor_ports hp (canonicalOriginalSegment hp c.val) p entry.val.2
  have bottomRead :
      (generalCutOutputEdgeEquiv data wf selection true (branchBottomEdge pA row)).val =
        (Whole).portEdge (if row.2 then
          (p (generalCutOutputAtomEquiv data wf selection true row.1).val).bottomSecond
        else (p (generalCutOutputAtomEquiv data wf selection true row.1).val).bottomFirst) := by
    refine readback.1.trans ?_
    cases row.2 <;> rfl
  have topRead :
      (generalCutOutputEdgeEquiv data wf selection true (branchTopEdge pA row)).val =
        (Whole).portEdge (if row.2 then
          (p (generalCutOutputAtomEquiv data wf selection true row.1).val).topSecond
        else (p (generalCutOutputAtomEquiv data wf selection true row.1).val).topFirst) := by
    refine readback.2.trans ?_
    cases row.2 <;> rfl
  have bottomPorts := congrArg (fun coordinate : (M).Atom × Bool =>
    (Whole).portEdge (if coordinate.2 then
      (p coordinate.1).bottomSecond else (p coordinate.1).bottomFirst)) decoded
  have topPorts := congrArg (fun coordinate : (M).Atom × Bool =>
    (Whole).portEdge (if coordinate.2 then
      (p coordinate.1).topSecond else (p coordinate.1).topFirst)) decoded
  constructor
  · refine bottomRead.trans (bottomPorts.trans
      ((congrArg (fun port : (M).Port => (Whole).portEdge port) ports.1).trans ?_))
    rw [ordered_port_readback,
      Incidence.portEdge_selected_bottom selected nonempty i member bounded]
  · refine topRead.trans (topPorts.trans
      ((congrArg (fun port : (M).Port => (Whole).portEdge port) ports.2).trans ?_))
    rw [ordered_port_readback,
      selected_top_output selected nonempty i member positive]

private theorem free_row_kind
    (p : (M).Definition73AtomBranchPresentationFamily)
    (entry : SelectedOriginalNeighbor data wf selection p) :
    (Free).atomKind
      (selectedOriginalNeighborEquivFreeRows data wf selection p entry).val.1 = .O := by
  rw [generalCutOutput_atomKind]
  change (M).atomKind (generalCutOutputAtomEquiv data wf selection true
    (selectedOriginalNeighborEquivFreeRows data wf selection p entry).val.1).val = .O
  have decoded := congrArg Prod.fst
    (selectedOriginalNeighborEquivFreeRows_decode data wf selection p entry)
  change (generalCutOutputAtomEquiv data wf selection true
    (selectedOriginalNeighborEquivFreeRows data wf selection p entry).val.1).val =
      (affectedNeighborCoordinate hp p selection entry.val).1 at decoded
  rw [decoded]
  exact (neighborCoordinate_spec hp p
    (canonicalOriginalSegment hp entry.val.1.val) entry.val.2).1

private theorem output_label_mem_free
    (c : AffectedOriginalClass hp selection)
    (output : OriginalOrderedOutput hp ha (canonicalOriginalSegment hp c.val)
      (canonicalOriginalSegment_isMaximal hp c.val)
      (affectedClass_atoms_nonempty hp selection c) selection
      (affectedClass_selected_nonempty hp selection c))
    (allocated : decide (GeneralCutEdgeFree data wf selection
      (generalCutEdgeNaming hp ha selection (Sum.inr ⟨c, Sum.inl output⟩))) = true) :
    (originalBondOutputEquiv hp ha (canonicalOriginalSegment hp c.val)
      (canonicalOriginalSegment_isMaximal hp c.val)
      (affectedClass_atoms_nonempty hp selection c) selection
      (affectedClass_selected_nonempty hp selection c)).symm output ∈
        ActualCutStarVectorSplit.freeBondFinset data wf selection c := by
  let bond := (originalBondOutputEquiv hp ha (canonicalOriginalSegment hp c.val)
    (canonicalOriginalSegment_isMaximal hp c.val)
    (affectedClass_atoms_nonempty hp selection c) selection
    (affectedClass_selected_nonempty hp selection c)).symm output
  let star : Definition73StarEdge Whole := generalCutStarNamedEquiv hp ha selection
    ⟨Sum.inr ⟨c, Sum.inl output⟩, orderedOutput_not_fixed _ _ output⟩
  have label : generalCutStarEdgeEquiv hp ha selection star =
      originalStarBlockEquiv hp selection (Sum.inr ⟨c, bond⟩) := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_affected hp ha selection c
      ⟨Sum.inl output, orderedOutput_not_fixed _ _ output⟩
  rw [ActualCutStarVectorSplit.mem_freeBondFinset_iff, ← label,
    ActualCutStarVectorSplit.originalStarSide_eq_actual, Equiv.symm_apply_apply]
  exact allocated

/-- Both explicit endpoint phase labels belong to the SAME actual free
bond block. This derives allocation; it is not an endpoint-alignment input. -/
theorem free_row_phase_labels_mem
    (p : (M).Definition73AtomBranchPresentationFamily)
    (entry : SelectedOriginalNeighbor data wf selection p) :
    let c := entry.val.1
    let i := internalIndex (canonicalOriginalSegment hp c.val) entry.val.2
    let selected := affectedSelectedIndices hp ha selection c
    let nonempty := affectedSelectedIndices_nonempty hp ha selection c
    let member := selected_internal_index data wf selection p entry
    let positive : 0 < i.val := by dsimp [i, internalIndex]; omega
    let bounded : i.val < (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length :=
      by
        have bound : entry.val.2.val <
            (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length - 1 :=
          entry.val.2.isLt
        change entry.val.2.val + 1 < _
        omega
    let labels := (originalBondOutputEquiv hp ha (canonicalOriginalSegment hp c.val)
      (canonicalOriginalSegment_isMaximal hp c.val)
      (affectedClass_atoms_nonempty hp selection c) selection
      (affectedClass_selected_nonempty hp selection c)).symm
    labels (Sum.inl ⟨i, member, bounded⟩) ∈
        ActualCutStarVectorSplit.freeBondFinset data wf selection c ∧
      labels (selectedUpperOutput selected nonempty i member positive) ∈
        ActualCutStarVectorSplit.freeBondFinset data wf selection c := by
  intro c i selected nonempty member positive bounded labels
  let row := (selectedOriginalNeighborEquivFreeRows data wf selection p entry).val
  let pA := generalCutOutputBranchPresentationFamily data wf selection true
    (generalCutOriginalBranchPresentationFamily hp ha selection p)
  have endpoints := free_row_named_endpoints data wf selection p entry
  constructor
  · apply output_label_mem_free data wf selection c
    rw [← endpoints.1]
    exact generalCutOutputEdgeEquiv_allocation data wf selection true (branchBottomEdge pA row)
  · apply output_label_mem_free data wf selection c
    rw [← endpoints.2]
    exact generalCutOutputEdgeEquiv_allocation data wf selection true (branchTopEdge pA row)

/-- Actual free-child O residual on the original phase chart, without a
diagonal/contact assumption. The predecessor phase, all times and the Bool
are literal; original top-bond and selected-predecessor labels are not conflated. -/
theorem free_row_residual_eq_label_difference
    (p : (M).Definition73AtomBranchPresentationFamily)
    (entry : SelectedOriginalNeighbor data wf selection p)
    (d : ℕ) (epsilon : ℝ) (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : (M).Atom → ℝ) :
    let c := entry.val.1
    let i := internalIndex (canonicalOriginalSegment hp c.val) entry.val.2
    let selected := affectedSelectedIndices hp ha selection c
    let nonempty := affectedSelectedIndices_nonempty hp ha selection c
    let member := selected_internal_index data wf selection p entry
    let positive : 0 < i.val := by dsimp [i, internalIndex]; omega
    let bounded : i.val < (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length :=
      by
        have bound : entry.val.2.val <
            (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length - 1 :=
          entry.val.2.isLt
        change entry.val.2.val + 1 < _
        omega
    let labels := (originalBondOutputEquiv hp ha (canonicalOriginalSegment hp c.val)
      (canonicalOriginalSegment_isMaximal hp c.val)
      (affectedClass_atoms_nonempty hp selection c) selection
      (affectedClass_selected_nonempty hp selection c)).symm
    let row := (selectedOriginalNeighborEquivFreeRows data wf selection p entry).val
    let pA := generalCutOutputBranchPresentationFamily data wf selection true
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    let state := generalCutOutputState data wf selection true
      (generalCutPhaseReader hp ha selection d phases, times)
    branchPrintedResidual pA epsilon state row =
      phases (labels (selectedUpperOutput selected nonempty i member positive)).val.val -
        phases (labels (Sum.inl ⟨i, member, bounded⟩)).val.val := by
  intro c i selected nonempty member positive bounded labels row pA state
  have endpoints := free_row_named_endpoints data wf selection p entry
  rw [branchPrintedResidual_of_overlap pA epsilon state row
    (free_row_kind data wf selection p entry)]
  change generalCutPhaseReader hp ha selection d phases
      (generalCutOutputEdgeEquiv data wf selection true (branchTopEdge pA row)).val -
    generalCutPhaseReader hp ha selection d phases
      (generalCutOutputEdgeEquiv data wf selection true (branchBottomEdge pA row)).val = _
  rw [endpoints.2, endpoints.1, generalCutPhaseReader_named_nonfixed,
    generalCutPhaseReader_named_nonfixed]

end
end Boltzmann.Molecule.ActualFreeConsumedBranchEquiv
