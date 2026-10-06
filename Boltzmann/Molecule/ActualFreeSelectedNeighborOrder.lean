module

public import Boltzmann.Molecule.ActualFreeConsumedBranchEquiv
public import Boltzmann.Molecule.ActualFreeConsumedNativeResidual

/-!
# Stable original-bond order for the actual free consumed rows

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFreeSelectedNeighborOrder

open Classical
open RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalPortBridge
open RawIncidence.OvSegment.OriginalCutIncidence
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.SelectedBondConditionalMeasure
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualCutStarVectorSplit ActualFreeConsumedBranchEquiv
open Definition812OrderedCut

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)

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

private theorem output_allocation
    (c : AffectedOriginalClass hp selection)
    (output : Output (affectedSelectedIndices hp ha selection c)
      (affectedSelectedIndices_nonempty hp ha selection c)) :
    GeneralCutEdgeFree data wf selection
        (generalCutEdgeNaming hp ha selection (Sum.inr ⟨c, Sum.inl output⟩)) ↔
      owner (affectedSelectedIndices hp ha selection c)
        (affectedSelectedIndices_nonempty hp ha selection c) output ∈
          affectedSelectedIndices hp ha selection c := by
  let A := affectedSelectedIndices hp ha selection c
  let nonempty := affectedSelectedIndices_nonempty hp ha selection c
  obtain ⟨port, incidence, atOwner⟩ :
      ∃ port : Incidence.OrderedPort (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length,
        Incidence.portEdge A nonempty port = Sum.inl output ∧
          port.val.1 = owner A nonempty output := by
    rcases output with down | boundary | internal
    · exact ⟨Incidence.bottomPort down.val down.property.2,
        Incidence.portEdge_selected_bottom A nonempty down.val down.property.1 down.property.2,
        rfl⟩
    · exact ⟨Incidence.topPort (anchor A nonempty) boundary.property,
        Incidence.portEdge_anchor_top A nonempty boundary.property, rfl⟩
    · exact ⟨Incidence.topPort internal.val internal.property.1,
        Incidence.portEdge_unselected_internal_top A nonempty internal.val
          internal.property.2.2 internal.property.1 internal.property.2.1, rfl⟩
  have cutEdge := ordered_port_readback data wf selection c port
  rw [incidence] at cutEdge
  rw [generalCutEdgeFree_iff_of_port data wf selection _
    (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp c.val) port).val cutEdge]
  rw [orderedOriginalBondPortEquiv_atom hp ha _
    (canonicalOriginalSegment_isMaximal hp c.val)
    (affectedClass_atoms_nonempty hp selection c), atOwner]
  exact (mem_originalSelectedIndices hp ha _
    (canonicalOriginalSegment_isMaximal hp c.val)
    (affectedClass_atoms_nonempty hp selection c) selection _).symm

private theorem owner_toOutput_mem_iff {q : ℕ}
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) (index : Fin q) :
    owner A nonempty (toOutput A nonempty index) ∈ A ↔
      index.val + 1 = (anchor A nonempty).val ∨ index.castSucc ∈ A := by
  by_cases higher : index.val < (anchor A nonempty).val
  · have ownerEq : owner A nonempty (toOutput A nonempty index) = index.succ := by
      apply Fin.ext
      change (owner A nonempty (toOutput A nonempty index)).val = index.val + 1
      rw [owner_toOutput_val, ite_eq_left higher]
    rw [ownerEq]
    constructor
    · intro selected
      have minimum := anchor_le A nonempty selected
      change (anchor A nonempty).val ≤ index.val + 1 at minimum
      exact Or.inl (by omega)
    · rintro (boundary | selected)
      · have same : index.succ = anchor A nonempty := Fin.ext boundary
        rw [same]
        exact anchor_mem A nonempty
      · have minimum := anchor_le A nonempty selected
        change (anchor A nonempty).val ≤ index.val at minimum
        omega
  · have ownerEq : owner A nonempty (toOutput A nonempty index) = index.castSucc := by
      apply Fin.ext
      change (owner A nonempty (toOutput A nonempty index)).val = index.val
      rw [owner_toOutput_val, ite_eq_right higher]
    rw [ownerEq]
    constructor
    · exact Or.inr
    · rintro (boundary | selected)
      · exact False.elim (higher (by omega))
      · exact selected

/-- Exact actual free-bond selection in original high-to-low indices.
The extra anchor-minus-one coordinate exists only when it is a real bond. -/
theorem mem_freeBondFinset_index_iff
    (c : AffectedOriginalClass hp selection)
    (bond : OriginalBond (canonicalOriginalSegment hp c.val)) :
    let index := (bondIndexEquiv (canonicalOriginalSegment hp c.val)).symm bond
    bond ∈ freeBondFinset data wf selection c ↔
      index.val + 1 = (anchor (affectedSelectedIndices hp ha selection c)
        (affectedSelectedIndices_nonempty hp ha selection c)).val ∨
      index.castSucc ∈ affectedSelectedIndices hp ha selection c := by
  intro index
  let output := originalBondOutputEquiv hp ha (canonicalOriginalSegment hp c.val)
    (canonicalOriginalSegment_isMaximal hp c.val)
    (affectedClass_atoms_nonempty hp selection c) selection
    (affectedClass_selected_nonempty hp selection c) bond
  let star : Definition73StarEdge Whole := generalCutStarNamedEquiv hp ha selection
    ⟨Sum.inr ⟨c, Sum.inl output⟩, orderedOutput_not_fixed _ _ output⟩
  have label : generalCutStarEdgeEquiv hp ha selection star =
      originalStarBlockEquiv hp selection (Sum.inr ⟨c, bond⟩) := by
    apply Subtype.ext
    change (generalCutStarEdgeEquiv hp ha selection star).val = bond.val.val
    have read := generalCutStarEdgeEquiv_affected hp ha selection c
      ⟨Sum.inl output, orderedOutput_not_fixed _ _ output⟩
    change (generalCutStarEdgeEquiv hp ha selection star).val =
      ((originalBondOutputEquiv hp ha (canonicalOriginalSegment hp c.val)
        (canonicalOriginalSegment_isMaximal hp c.val)
        (affectedClass_atoms_nonempty hp selection c) selection
        (affectedClass_selected_nonempty hp selection c)).symm output).val.val at read
    simpa only [output, Equiv.symm_apply_apply] using read
  rw [mem_freeBondFinset_iff, ← label, originalStarSide_eq_actual, Equiv.symm_apply_apply]
  change decide (GeneralCutEdgeFree data wf selection
    (generalCutEdgeNaming hp ha selection (Sum.inr ⟨c, Sum.inl output⟩))) = true ↔ _
  rw [decide_eq_true_eq, output_allocation]
  exact owner_toOutput_mem_iff _ _ index

private theorem selectedOrder_strictMono {N : RawIncidence} (segment : N.OvSegment)
    (chosen : Finset (OriginalBond segment)) :
    StrictMono (fun i : Fin (selectedBondList segment chosen).length =>
      ((bondIndexEquiv segment).symm (selectedOrder segment chosen i).val).val) := by
  have original : (originalBondList segment).Pairwise
      (fun first last => ((bondIndexEquiv segment).symm first).val <
        ((bondIndexEquiv segment).symm last).val) := by
    rw [originalBondList, List.pairwise_ofFn]
    intro first last before
    change first.val < last.val at before
    simpa only [Equiv.symm_apply_apply] using before
  have retained := original.filter (fun bond => decide (bond ∈ chosen))
  intro first last before
  exact retained.rel_get_of_lt before

private theorem neighborAtom_index
    (p : (M).Definition73AtomBranchPresentationFamily)
    (c : AffectedOriginalClass hp selection)
    (index : Neighbor (canonicalOriginalSegment hp c.val)) :
    (neighborCoordinate hp p (canonicalOriginalSegment hp c.val) index).1 =
      (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp c.val)
        (canonicalOriginalSegment_isMaximal hp c.val)
        (affectedClass_atoms_nonempty hp selection c)
        ⟨index.val + 1, by have := index.isLt; omega⟩).val := by
  let row := neighborCoordinate hp p (canonicalOriginalSegment hp c.val) index
  have ports := ActualFreeConsumedBranchEquiv.neighbor_ports hp
    (canonicalOriginalSegment hp c.val) p index
  have bottomAtom : (M).portAtom
      (if row.2 then (p row.1).bottomSecond else (p row.1).bottomFirst) = row.1 := by
    cases row.2
    · exact (((M).mem_bottomPortsAt _ _).mp (p row.1).bottomFirst_mem).1
    · exact (((M).mem_bottomPortsAt _ _).mp (p row.1).bottomSecond_mem).1
  have same := congrArg (M).portAtom ports.1
  change (M).portAtom
      (if row.2 then (p row.1).bottomSecond else (p row.1).bottomFirst) =
    (M).portAtom (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp c.val)
      (Incidence.bottomPort
        (internalIndex (canonicalOriginalSegment hp c.val) index) _)).val at same
  rw [bottomAtom, orderedOriginalBondPortEquiv_atom hp ha _
    (canonicalOriginalSegment_isMaximal hp c.val)
    (affectedClass_atoms_nonempty hp selection c)] at same
  exact same

private abbrev freeList (c : AffectedOriginalClass hp selection) :=
  selectedBondList (canonicalOriginalSegment hp c.val) (freeBondFinset data wf selection c)

private abbrev freeOrder (c : AffectedOriginalClass hp selection) :
    Fin (freeList data wf selection c).length ≃
      {bond : OriginalBond (canonicalOriginalSegment hp c.val) //
        bond ∈ freeBondFinset data wf selection c} :=
  selectedOrder (canonicalOriginalSegment hp c.val) (freeBondFinset data wf selection c)

private abbrev freeIndex (c : AffectedOriginalClass hp selection)
    (index : Fin (freeList data wf selection c).length) :=
  (bondIndexEquiv (canonicalOriginalSegment hp c.val)).symm
    (freeOrder data wf selection c index).val

private theorem freeList_index_lt (c : AffectedOriginalClass hp selection)
    (index : Fin ((freeList data wf selection c).length - 1)) :
    index.val < (freeList data wf selection c).length := by
  have bound := index.isLt
  omega

private theorem freeList_succ_lt (c : AffectedOriginalClass hp selection)
    (index : Fin ((freeList data wf selection c).length - 1)) :
    index.val + 1 < (freeList data wf selection c).length := by
  have bound := index.isLt
  omega

/-- Literal adjacent positions in the already existing stable free-bond lists. -/
abbrev FreeChainNeighbor :=
  Σ c : AffectedOriginalClass hp selection, Fin ((freeList data wf selection c).length - 1)

private theorem lower_internal (c : AffectedOriginalClass hp selection)
    (index : Fin ((freeList data wf selection c).length - 1)) :
    let lower := freeIndex data wf selection c
      ⟨index.val + 1, by have := index.isLt; omega⟩
    0 < lower.val ∧ lower.castSucc ∈ affectedSelectedIndices hp ha selection c := by
  intro lower
  let upper := freeIndex data wf selection c
    ⟨index.val, by have := index.isLt; omega⟩
  have before : upper.val < lower.val :=
    selectedOrder_strictMono (canonicalOriginalSegment hp c.val)
      (freeBondFinset data wf selection c) (by change index.val < index.val + 1; omega)
  have lowFree := (freeOrder data wf selection c
    ⟨index.val + 1, by have := index.isLt; omega⟩).property
  have upFree := (freeOrder data wf selection c
    ⟨index.val, by have := index.isLt; omega⟩).property
  have lowCase := (mem_freeBondFinset_index_iff data wf selection c _).mp lowFree
  have upCase := (mem_freeBondFinset_index_iff data wf selection c _).mp upFree
  refine ⟨by omega, ?_⟩
  rcases lowCase with boundary | chosen
  · rcases upCase with upBoundary | upChosen
    · change lower.val + 1 = _ at boundary
      change upper.val + 1 = _ at upBoundary
      omega
    · have minimum := anchor_le _ (affectedSelectedIndices_nonempty hp ha selection c) upChosen
      change lower.val + 1 = _ at boundary
      change _ ≤ upper.val at minimum
      omega
  · exact chosen

/-- The original row associated with the lower coordinate of a literal
stable free-chain neighbor. Its selected membership is derived internally. -/
def freeChainNeighborOriginal
    (p : (M).Definition73AtomBranchPresentationFamily)
    (neighbor : FreeChainNeighbor data wf selection) :
    SelectedOriginalNeighbor data wf selection p := by
  let c := neighbor.1
  let lower := freeIndex data wf selection c
    ⟨neighbor.2.val + 1, freeList_succ_lt data wf selection neighbor.1 neighbor.2⟩
  have internal := lower_internal data wf selection c neighbor.2
  let original : Neighbor (canonicalOriginalSegment hp c.val) :=
    ⟨lower.val - 1, by have := lower.isLt; have := internal.1; omega⟩
  refine ⟨⟨c, original⟩, ?_⟩
  change (neighborCoordinate hp p (canonicalOriginalSegment hp c.val) original).1 ∈ selection
  rw [neighborAtom_index data wf selection p c original]
  have same : (⟨original.val + 1, by have := original.isLt; omega⟩ :
      Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length + 1)) =
        lower.castSucc := by
    apply Fin.ext
    change lower.val - 1 + 1 = lower.val
    have := internal.1
    omega
  rw [same]
  exact (mem_originalSelectedIndices hp ha _
    (canonicalOriginalSegment_isMaximal hp c.val)
    (affectedClass_atoms_nonempty hp selection c) selection _).mp internal.2

private theorem chainToOriginal_injective
    (p : (M).Definition73AtomBranchPresentationFamily) :
    Function.Injective (freeChainNeighborOriginal data wf selection p) := by
  rintro ⟨firstClass, first⟩ ⟨lastClass, last⟩ equal
  have classes := congrArg
    (fun entry : SelectedOriginalNeighbor data wf selection p => entry.val.1) equal
  change firstClass = lastClass at classes
  subst lastClass
  have indices := congrArg
    (fun entry : SelectedOriginalNeighbor data wf selection p => entry.val.2.val) equal
  change (freeIndex data wf selection firstClass
      ⟨first.val + 1, by have := first.isLt; omega⟩).val - 1 =
    (freeIndex data wf selection firstClass
      ⟨last.val + 1, by have := last.isLt; omega⟩).val - 1 at indices
  have firstPositive := (lower_internal data wf selection firstClass first).1
  have lastPositive := (lower_internal data wf selection firstClass last).1
  have sameRank : freeIndex data wf selection firstClass
      ⟨first.val + 1, by have := first.isLt; omega⟩ =
    freeIndex data wf selection firstClass
      ⟨last.val + 1, by have := last.isLt; omega⟩ := Fin.ext (by omega)
  have sameBond := (bondIndexEquiv (canonicalOriginalSegment hp firstClass.val)).symm.injective
    sameRank
  have samePosition := (freeOrder data wf selection firstClass).injective (Subtype.ext sameBond)
  have sameValue := congrArg Fin.val samePosition
  have same : first = last := Fin.ext (by dsimp only at sameValue; omega)
  subst last
  rfl

private theorem exists_free_before_internal
    (c : AffectedOriginalClass hp selection)
    (index : Fin (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length)
    (positive : 0 < index.val)
    (selected : index.castSucc ∈ affectedSelectedIndices hp ha selection c) :
    ∃ earlier : {bond : OriginalBond (canonicalOriginalSegment hp c.val) //
        bond ∈ freeBondFinset data wf selection c},
      ((bondIndexEquiv (canonicalOriginalSegment hp c.val)).symm earlier.val).val < index.val := by
  let A := affectedSelectedIndices hp ha selection c
  let nonempty := affectedSelectedIndices_nonempty hp ha selection c
  by_cases atAnchor : index.castSucc = anchor A nonempty
  · let before : Fin (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length :=
      ⟨index.val - 1, by have := index.isLt; omega⟩
    refine ⟨⟨bondIndexEquiv _ before, ?_⟩, ?_⟩
    · apply (mem_freeBondFinset_index_iff data wf selection c _).mpr
      left
      rw [Equiv.symm_apply_apply]
      have same : index.val = (anchor A nonempty).val := congrArg Fin.val atAnchor
      dsimp only [before]
      change index.val - 1 + 1 = (anchor A nonempty).val
      omega
    · rw [Equiv.symm_apply_apply]
      change index.val - 1 < index.val
      omega
  · let predecessor := Incidence.selectedPredecessor A nonempty index.castSucc selected atAnchor
    have properties := Incidence.selectedPredecessor_mem_lt A nonempty index.castSucc selected atAnchor
    have beforeBound : predecessor.val < index.val := properties.2
    let before : Fin (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length :=
      ⟨predecessor.val, by have := index.isLt; omega⟩
    refine ⟨⟨bondIndexEquiv _ before, ?_⟩, ?_⟩
    · apply (mem_freeBondFinset_index_iff data wf selection c _).mpr
      right
      rw [Equiv.symm_apply_apply]
      exact properties.1
    · rw [Equiv.symm_apply_apply]
      exact properties.2

private theorem chainToOriginal_surjective
    (p : (M).Definition73AtomBranchPresentationFamily) :
    Function.Surjective (freeChainNeighborOriginal data wf selection p) := by
  rintro ⟨⟨c, index⟩, selected⟩
  let lower : Fin (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length :=
    ⟨index.val + 1, by have := index.isLt; omega⟩
  have chosen : lower.castSucc ∈ affectedSelectedIndices hp ha selection c := by
    apply (mem_originalSelectedIndices hp ha _
      (canonicalOriginalSegment_isMaximal hp c.val)
      (affectedClass_atoms_nonempty hp selection c) selection _).mpr
    change (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp c.val)
      (canonicalOriginalSegment_isMaximal hp c.val)
      (affectedClass_atoms_nonempty hp selection c)
      ⟨index.val + 1, by have := index.isLt; omega⟩).val ∈ selection
    rw [← neighborAtom_index data wf selection p c index]
    exact selected
  have lowerFree : bondIndexEquiv (canonicalOriginalSegment hp c.val) lower ∈
      freeBondFinset data wf selection c := by
    apply (mem_freeBondFinset_index_iff data wf selection c _).mpr
    rw [Equiv.symm_apply_apply]
    exact Or.inr chosen
  let lowerPosition := (freeOrder data wf selection c).symm ⟨_, lowerFree⟩
  obtain ⟨earlier, before⟩ := exists_free_before_internal data wf selection c lower
    (by dsimp [lower]; omega) chosen
  let earlierPosition := (freeOrder data wf selection c).symm earlier
  have order : earlierPosition < lowerPosition := by
    apply (selectedOrder_strictMono (canonicalOriginalSegment hp c.val)
      (freeBondFinset data wf selection c)).lt_iff_lt.mp
    simpa only [earlierPosition, lowerPosition, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply] using before
  have positive : 0 < lowerPosition.val := by omega
  let neighbor : Fin ((freeList data wf selection c).length - 1) :=
    ⟨lowerPosition.val - 1, by
      have bound : lowerPosition.val < (freeList data wf selection c).length :=
        lowerPosition.isLt
      omega⟩
  refine ⟨⟨c, neighbor⟩, ?_⟩
  apply Subtype.ext
  change (⟨c, (freeChainNeighborOriginal data wf selection p ⟨c, neighbor⟩).val.2⟩ :
    AffectedNeighbor hp selection) = ⟨c, index⟩
  apply congrArg (fun i : Neighbor (canonicalOriginalSegment hp c.val) =>
    (⟨c, i⟩ : AffectedNeighbor hp selection))
  apply Fin.ext
  change (freeIndex data wf selection c
    ⟨neighbor.val + 1, by have := neighbor.isLt; omega⟩).val - 1 = index.val
  have next : (⟨neighbor.val + 1, by have := neighbor.isLt; omega⟩ :
      Fin (freeList data wf selection c).length) = lowerPosition := by
    apply Fin.ext
    change lowerPosition.val - 1 + 1 = lowerPosition.val
    omega
  rw [next]
  change ((bondIndexEquiv (canonicalOriginalSegment hp c.val)).symm
    (freeOrder data wf selection c lowerPosition).val).val - 1 = index.val
  simp only [lowerPosition, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  change index.val + 1 - 1 = index.val
  omega

/-- Exact stable selected-chain neighbor correspondence with the ORIGINAL
consumed mask on the actual free child. No second child mask is formed. -/
def freeChainNeighborEquivInheritedRows
    (p : (M).Definition73AtomBranchPresentationFamily) :
    FreeChainNeighbor data wf selection ≃ InheritedFreeRow data wf selection p :=
  (Equiv.ofBijective (freeChainNeighborOriginal data wf selection p)
    ⟨chainToOriginal_injective data wf selection p,
      chainToOriginal_surjective data wf selection p⟩).trans
    (selectedOriginalNeighborEquivFreeRows data wf selection p)

private theorem adjacent_upper_maximal
    (c : AffectedOriginalClass hp selection)
    (index : Fin ((freeList data wf selection c).length - 1))
    (other : {bond : OriginalBond (canonicalOriginalSegment hp c.val) //
      bond ∈ freeBondFinset data wf selection c})
    (before : ((bondIndexEquiv (canonicalOriginalSegment hp c.val)).symm other.val).val <
      (freeIndex data wf selection c ⟨index.val + 1, by have := index.isLt; omega⟩).val) :
    ((bondIndexEquiv (canonicalOriginalSegment hp c.val)).symm other.val).val ≤
      (freeIndex data wf selection c ⟨index.val, by have := index.isLt; omega⟩).val := by
  let position := (freeOrder data wf selection c).symm other
  have positionBefore : position <
      (⟨index.val + 1, by have := index.isLt; omega⟩ :
        Fin (freeList data wf selection c).length) := by
    apply (selectedOrder_strictMono (canonicalOriginalSegment hp c.val)
      (freeBondFinset data wf selection c)).lt_iff_lt.mp
    simpa only [position, Equiv.apply_symm_apply] using before
  have lePosition : position ≤
      (⟨index.val, by have := index.isLt; omega⟩ :
        Fin (freeList data wf selection c).length) := by
    change position.val ≤ index.val
    change position.val < index.val + 1 at positionBefore
    omega
  have leRank := (selectedOrder_strictMono (canonicalOriginalSegment hp c.val)
    (freeBondFinset data wf selection c)).monotone lePosition
  simpa only [position, Equiv.apply_symm_apply] using leRank

private theorem upper_label_eq
    (c : AffectedOriginalClass hp selection)
    (index : Fin ((freeList data wf selection c).length - 1)) :
    let lower := freeIndex data wf selection c
      ⟨index.val + 1, by have := index.isLt; omega⟩
    let selected := (lower_internal data wf selection c index).2
    let positive := (lower_internal data wf selection c index).1
    let labels := (originalBondOutputEquiv hp ha (canonicalOriginalSegment hp c.val)
      (canonicalOriginalSegment_isMaximal hp c.val)
      (affectedClass_atoms_nonempty hp selection c) selection
      (affectedClass_selected_nonempty hp selection c)).symm
    labels (selectedUpperOutput (affectedSelectedIndices hp ha selection c)
      (affectedSelectedIndices_nonempty hp ha selection c) lower.castSucc selected positive) =
        (freeOrder data wf selection c
          ⟨index.val, by have := index.isLt; omega⟩).val := by
  intro lower selected positive labels
  let upper := freeIndex data wf selection c ⟨index.val, by have := index.isLt; omega⟩
  let A := affectedSelectedIndices hp ha selection c
  let nonempty := affectedSelectedIndices_nonempty hp ha selection c
  have before : upper.val < lower.val :=
    selectedOrder_strictMono (canonicalOriginalSegment hp c.val)
      (freeBondFinset data wf selection c) (by change index.val < index.val + 1; omega)
  have upperCase := (mem_freeBondFinset_index_iff data wf selection c _).mp
    (freeOrder data wf selection c ⟨index.val, by have := index.isLt; omega⟩).property
  apply (bondIndexEquiv (canonicalOriginalSegment hp c.val)).symm.injective
  apply Fin.ext
  change ((bondIndexEquiv (canonicalOriginalSegment hp c.val)).symm
    (bondIndexEquiv (canonicalOriginalSegment hp c.val)
      (fromOutput A nonempty
        (selectedUpperOutput A nonempty lower.castSucc selected positive)))).val = upper.val
  rw [Equiv.symm_apply_apply]
  by_cases atAnchor : lower.castSucc = anchor A nonempty
  · rw [selectedUpperOutput, dite_eq_left atAnchor, fromOutput_topBoundary]
    have atAnchorValue := congrArg Fin.val atAnchor
    change lower.val = (anchor A nonempty).val at atAnchorValue
    rcases upperCase with boundary | chosen
    · change upper.val + 1 = (anchor A nonempty).val at boundary
      omega
    · have minimum := anchor_le A nonempty chosen
      change (anchor A nonempty).val ≤ upper.val at minimum
      omega
  · rw [selectedUpperOutput, dite_eq_right atAnchor, fromOutput_selectedDown]
    let predecessor := Incidence.selectedPredecessor A nonempty lower.castSucc selected atAnchor
    have predecessorData := Incidence.selectedPredecessor_mem_lt A nonempty
      lower.castSucc selected atAnchor
    have predecessorBefore : predecessor.val < lower.val := predecessorData.2
    let rank : Fin (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length :=
      ⟨predecessor.val, by have := lower.isLt; omega⟩
    have inFree : bondIndexEquiv (canonicalOriginalSegment hp c.val) rank ∈
        freeBondFinset data wf selection c := by
      apply (mem_freeBondFinset_index_iff data wf selection c _).mpr
      rw [Equiv.symm_apply_apply]
      exact Or.inr predecessorData.1
    have maximal := adjacent_upper_maximal data wf selection c index
      ⟨bondIndexEquiv _ rank, inFree⟩ (by
        rw [Equiv.symm_apply_apply]
        exact predecessorBefore)
    rw [Equiv.symm_apply_apply] at maximal
    change predecessor.val ≤ upper.val at maximal
    rcases upperCase with boundary | chosen
    · have minimum := anchor_le A nonempty predecessorData.1
      change (anchor A nonempty).val ≤ predecessor.val at minimum
      change upper.val + 1 = (anchor A nonempty).val at boundary
      omega
    · have lePredecessor := Incidence.le_selectedPredecessor A nonempty
        lower.castSucc selected atAnchor upper.castSucc chosen before
      change upper.val ≤ predecessor.val at lePredecessor
      change predecessor.val = upper.val
      omega

private theorem labels_at_internal
    (c : AffectedOriginalClass hp selection)
    (index : Fin ((freeList data wf selection c).length - 1))
    (i : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length + 1))
    (member : i ∈ affectedSelectedIndices hp ha selection c)
    (positive : 0 < i.val)
    (bounded : i.val < (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length)
    (same : i = (freeIndex data wf selection c
      ⟨index.val + 1, freeList_succ_lt data wf selection c index⟩).castSucc) :
    let labels := (originalBondOutputEquiv hp ha (canonicalOriginalSegment hp c.val)
      (canonicalOriginalSegment_isMaximal hp c.val)
      (affectedClass_atoms_nonempty hp selection c) selection
      (affectedClass_selected_nonempty hp selection c)).symm
    labels (selectedUpperOutput (affectedSelectedIndices hp ha selection c)
        (affectedSelectedIndices_nonempty hp ha selection c) i member positive) =
      (freeOrder data wf selection c
        ⟨index.val, freeList_index_lt data wf selection c index⟩).val ∧
    labels (Sum.inl ⟨i, member, bounded⟩) =
      (freeOrder data wf selection c
        ⟨index.val + 1, freeList_succ_lt data wf selection c index⟩).val := by
  subst i
  constructor
  · exact upper_label_eq data wf selection c index
  · apply (bondIndexEquiv (canonicalOriginalSegment hp c.val)).symm.injective
    change (bondIndexEquiv (canonicalOriginalSegment hp c.val)).symm
      (bondIndexEquiv (canonicalOriginalSegment hp c.val)
        (fromOutput (affectedSelectedIndices hp ha selection c)
          (affectedSelectedIndices_nonempty hp ha selection c)
          (Sum.inl ⟨(freeIndex data wf selection c
            ⟨index.val + 1, freeList_succ_lt data wf selection c index⟩).castSucc,
              member, bounded⟩))) = _
    rw [Equiv.symm_apply_apply]
    apply Fin.ext
    rw [fromOutput_selectedDown]
    rfl

/-- The actual child STAR labels used by its native residual law are the
two consecutive members of the SAME stable selected list. This exposes the
already proved label square for arbitrary native inputs, not only chart images. -/
theorem freeChainNeighbor_native_bonds
    (p : (M).Definition73AtomBranchPresentationFamily)
    (c : AffectedOriginalClass hp selection)
    (index : Fin ((freeList data wf selection c).length - 1)) :
    let entry := freeChainNeighborOriginal data wf selection p ⟨c, index⟩
    ActualFreeConsumedNativeResidual.freeRowTopBond data wf selection p entry =
      freeBondFinsetSubtypeEquiv data wf selection c
        (freeOrder data wf selection c ⟨index.val, by have := index.isLt; omega⟩) ∧
    ActualFreeConsumedNativeResidual.freeRowBottomBond data wf selection p entry =
      freeBondFinsetSubtypeEquiv data wf selection c
        (freeOrder data wf selection c ⟨index.val + 1, by have := index.isLt; omega⟩) := by
  intro entry
  let i := internalIndex (canonicalOriginalSegment hp c.val) entry.val.2
  let lowerIndex := freeIndex data wf selection c
    ⟨index.val + 1, by have := index.isLt; omega⟩
  have same : i = lowerIndex.castSucc := by
    apply Fin.ext
    change lowerIndex.val - 1 + 1 = lowerIndex.val
    have positive := (lower_internal data wf selection c index).1
    change 0 < lowerIndex.val at positive
    omega
  have member : i ∈ affectedSelectedIndices hp ha selection c := by
    rw [same]
    exact (lower_internal data wf selection c index).2
  have positive : 0 < i.val := by
    rw [same]
    exact (lower_internal data wf selection c index).1
  have bounded : i.val < (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length := by
    rw [same]
    exact lowerIndex.isLt
  have endpoints := labels_at_internal data wf selection c index i member positive bounded same
  constructor
  · apply Subtype.ext
    exact endpoints.1
  · apply Subtype.ext
    exact endpoints.2

/-- The inherited original free row is exactly the adjacent stable
selected-bond residual, on the actual cut phase reader and with the original
Bool and clocks. No diagonal/contact support or child mask is assumed. -/
theorem inheritedFreeRow_residual_eq_selected_difference
    (p : (M).Definition73AtomBranchPresentationFamily)
    (c : AffectedOriginalClass hp selection)
    (index : Fin ((freeList data wf selection c).length - 1))
    (d : ℕ) (epsilon : ℝ) (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : (M).Atom → ℝ) :
    let row := (freeChainNeighborEquivInheritedRows data wf selection p ⟨c, index⟩).val
    let pA := generalCutOutputBranchPresentationFamily data wf selection true
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    let state := generalCutOutputState data wf selection true
      (generalCutPhaseReader hp ha selection d phases, times)
    let upper := (freeOrder data wf selection c
      ⟨index.val, by have := index.isLt; omega⟩).val
    let lower := (freeOrder data wf selection c
      ⟨index.val + 1, by have := index.isLt; omega⟩).val
    branchPrintedResidual pA epsilon state row = phases upper.val.val - phases lower.val.val := by
  intro row pA state upper lower
  let entry := freeChainNeighborOriginal data wf selection p ⟨c, index⟩
  let i := internalIndex (canonicalOriginalSegment hp c.val) entry.val.2
  let lowerIndex := freeIndex data wf selection c
    ⟨index.val + 1, by have := index.isLt; omega⟩
  have same : i = lowerIndex.castSucc := by
    apply Fin.ext
    change lowerIndex.val - 1 + 1 = lowerIndex.val
    have positive := (lower_internal data wf selection c index).1
    change 0 < lowerIndex.val at positive
    omega
  have member : i ∈ affectedSelectedIndices hp ha selection c := by
    rw [same]
    exact (lower_internal data wf selection c index).2
  have positive : 0 < i.val := by
    rw [same]
    exact (lower_internal data wf selection c index).1
  have bounded : i.val < (bondEdgesHighToLow (canonicalOriginalSegment hp c.val)).length := by
    rw [same]
    exact lowerIndex.isLt
  let labels := (originalBondOutputEquiv hp ha (canonicalOriginalSegment hp c.val)
    (canonicalOriginalSegment_isMaximal hp c.val)
    (affectedClass_atoms_nonempty hp selection c) selection
    (affectedClass_selected_nonempty hp selection c)).symm
  have endpoints := labels_at_internal data wf selection c index i member positive bounded same
  have residual := free_row_residual_eq_label_difference data wf selection p entry
    d epsilon phases times
  change branchPrintedResidual pA epsilon state row =
    phases (labels (selectedUpperOutput (affectedSelectedIndices hp ha selection c)
      (affectedSelectedIndices_nonempty hp ha selection c) i member positive)).val.val -
      phases (labels (Sum.inl ⟨i, member, bounded⟩)).val.val at residual
  rw [endpoints.1, endpoints.2] at residual
  exact residual

end
end Boltzmann.Molecule.ActualFreeSelectedNeighborOrder
