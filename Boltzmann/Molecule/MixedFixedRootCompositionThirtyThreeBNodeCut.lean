module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNode
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBFacts

/-!
# The bottom-end bookkeeping of a two-sided `{33B}` cut, keyed on its ends

Locked arXiv:2408.07818v3, Definition 8.12 (printed pp. 71–72).

`TwoSidedCutE.ofFacts` assembles the incidence record `TwoSidedCutE` of a
two-sided cut from the same seven facts as `TwoSiteFacts.toCut`, keyed on the
two fixed ends of the leaf instead of a serial geometry (so that it serves
every case of Proposition 9.3(2)): the literal reassembly of the parent's
bottom ends from both outputs' inherited bottom ends (via the existing
whole-cut bottom-end sum and the inherited bottom-end embedding), and the
four reading identities from the existing whole-cut phase reader and
original-state recovery.

## Nonclaims

No measure statement; the seven facts are produced separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open GeneralCutRawStateRecovery GeneralCutOutputBoundaryKernels
open RawIncidence.OvSegment.GeneralCutOriginalFactors RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutInheritedEnds RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutPhaseEmbedding RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutStarData
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

section Ends

variable {data : MoleculeData} {wf : data.WellFormed} {selection : Finset data.incidence.Atom}

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "awf" => generalCutOutputData_wellFormed data wf selection true
local notation "bwf" => generalCutOutputData_wellFormed data wf selection false
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- A full parent's inherited bottom ends are never fixed, while a fixed
bottom end of the leaf is fixed: it is a new end. -/
theorem fixedBottom_new (full : data.IsFull) (bottomEdge : (OutF).BottomEnd)
    (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges)
    (original : data.incidence.BottomEnd) :
    generalCutOutputBottomEndDecoder data wf selection false bottomEdge ≠
      generalCutBottomEndEmbedding hp ha selection original := by
  intro same
  have wholeFixed := (generalCutOutputEdgeEquiv_fixed_iff data wf selection false
    bottomEdge.1).mp bottomFixed
  rw [← generalCutOutputBottomEndDecoder_edge, same,
    RawIncidence.mem_fixedEndEdges] at wholeFixed
  have form := generalCutBottomEndEmbedding_form hp ha selection original
  change (generalCutIncidence hp ha selection).edgeForm
    (generalCutBottomEndEmbedding hp ha selection original).val = _ at wholeFixed
  rw [form] at wholeFixed
  exact (data.incidence.isFull_iff_no_fixedEnd).mp full original.val wholeFixed

theorem inheritedBottom_inl_iff_of {freeBottom : (OutT).BottomEnd}
    (freeBottom_new : ∀ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection true freeBottom ≠
        generalCutBottomEndEmbedding hp ha selection original)
    (free_inherited : ∀ edge : (OutT).BottomEnd, edge ≠ freeBottom →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection true edge =
          generalCutBottomEndEmbedding hp ha selection original)
    (edge : (OutT).BottomEnd) :
    InheritedBottom (Sum.inl edge) ↔ edge ≠ freeBottom := by
  unfold InheritedBottom
  rw [outputBottomSum_inl, Set.mem_range]
  constructor
  · rintro ⟨original, same⟩ equal
    subst equal
    exact freeBottom_new original same.symm
  · intro different
    obtain ⟨original, same⟩ := free_inherited edge different
    exact ⟨original, same.symm⟩

theorem inheritedBottom_inr_iff_of (full : data.IsFull) {bottomEdge : (OutF).BottomEnd}
    (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges)
    (leaf_inherited : ∀ edge : (OutF).BottomEnd, edge ≠ bottomEdge →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection false edge =
          generalCutBottomEndEmbedding hp ha selection original)
    (edge : (OutF).BottomEnd) :
    InheritedBottom (Sum.inr edge) ↔ edge ≠ bottomEdge := by
  unfold InheritedBottom
  rw [outputBottomSum_inr, Set.mem_range]
  constructor
  · rintro ⟨original, same⟩ equal
    subst equal
    exact fixedBottom_new full edge bottomFixed original same.symm
  · intro different
    obtain ⟨original, same⟩ := leaf_inherited edge different
    exact ⟨original, same.symm⟩

/-- Reassembly of the parent's bottom ends from both outputs' inherited
bottom ends, keyed on the new free bottom and the leaf's fixed bottom. -/
def bottomSplitOf (full : data.IsFull) {freeBottom : (OutT).BottomEnd}
    {bottomEdge : (OutF).BottomEnd} (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges)
    (freeBottom_new : ∀ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection true freeBottom ≠
        generalCutBottomEndEmbedding hp ha selection original)
    (free_inherited : ∀ edge : (OutT).BottomEnd, edge ≠ freeBottom →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection true edge =
          generalCutBottomEndEmbedding hp ha selection original)
    (leaf_inherited : ∀ edge : (OutF).BottomEnd, edge ≠ bottomEdge →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection false edge =
          generalCutBottomEndEmbedding hp ha selection original) :
    data.incidence.BottomEnd ≃
      {edge : (OutT).BottomEnd // edge ≠ freeBottom} ⊕
        {edge : (OutF).BottomEnd // edge ≠ bottomEdge} :=
  (Equiv.ofInjective (inheritedEmbedding (data := data) (wf := wf) (selection := selection))
      (inheritedEmbedding (data := data) (wf := wf) (selection := selection)).injective).trans
    ((Equiv.subtypeEquiv (p := fun whole => whole ∈
          Set.range (inheritedEmbedding (data := data) (wf := wf) (selection := selection)))
        (q := InheritedBottom (data := data) (wf := wf) (selection := selection))
        (outputBottomSum data wf selection).symm
        (fun whole => by
          unfold InheritedBottom
          simp only [Equiv.apply_symm_apply])).trans
      (Equiv.subtypeSum.trans (Equiv.sumCongr
        (Equiv.subtypeEquivRight (inheritedBottom_inl_iff_of freeBottom_new free_inherited))
        (Equiv.subtypeEquivRight
          (inheritedBottom_inr_iff_of full bottomFixed leaf_inherited)))))

theorem embedding_bottomSplitOf_symm_inl (full : data.IsFull) {freeBottom : (OutT).BottomEnd}
    {bottomEdge : (OutF).BottomEnd} (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges)
    (freeBottom_new : ∀ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection true freeBottom ≠
        generalCutBottomEndEmbedding hp ha selection original)
    (free_inherited : ∀ edge : (OutT).BottomEnd, edge ≠ freeBottom →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection true edge =
          generalCutBottomEndEmbedding hp ha selection original)
    (leaf_inherited : ∀ edge : (OutF).BottomEnd, edge ≠ bottomEdge →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection false edge =
          generalCutBottomEndEmbedding hp ha selection original)
    (edge : {edge : (OutT).BottomEnd // edge ≠ freeBottom}) :
    inheritedEmbedding ((bottomSplitOf full bottomFixed freeBottom_new free_inherited
      leaf_inherited).symm (Sum.inl edge)) =
      generalCutOutputBottomEndDecoder data wf selection true edge.1 := by
  unfold bottomSplitOf
  simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl]
  rw [Equiv.apply_ofInjective_symm (inheritedEmbedding (data := data) (wf := wf)
    (selection := selection)).injective]
  rfl

theorem embedding_bottomSplitOf_symm_inr (full : data.IsFull) {freeBottom : (OutT).BottomEnd}
    {bottomEdge : (OutF).BottomEnd} (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges)
    (freeBottom_new : ∀ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection true freeBottom ≠
        generalCutBottomEndEmbedding hp ha selection original)
    (free_inherited : ∀ edge : (OutT).BottomEnd, edge ≠ freeBottom →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection true edge =
          generalCutBottomEndEmbedding hp ha selection original)
    (leaf_inherited : ∀ edge : (OutF).BottomEnd, edge ≠ bottomEdge →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection false edge =
          generalCutBottomEndEmbedding hp ha selection original)
    (edge : {edge : (OutF).BottomEnd // edge ≠ bottomEdge}) :
    inheritedEmbedding ((bottomSplitOf full bottomFixed freeBottom_new free_inherited
      leaf_inherited).symm (Sum.inr edge)) =
      generalCutOutputBottomEndDecoder data wf selection false edge.1 := by
  unfold bottomSplitOf
  simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr]
  rw [Equiv.apply_ofInjective_symm (inheritedEmbedding (data := data) (wf := wf)
    (selection := selection)).injective]
  rfl

/-- **Assembly of the incidence record of a two-sided cut from its seven
facts**, keyed on the two fixed ends. -/
def TwoSidedCutE.ofFacts (full : data.IsFull) {topEdge : (OutF).Edge}
    {bottomEdge : (OutF).BottomEnd} (topFixed : topEdge ∈ (OutF).fixedEndEdges)
    (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges)
    (freeBottom : (OutT).BottomEnd)
    (freeBottom_new : ∀ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection true freeBottom ≠
        generalCutBottomEndEmbedding hp ha selection original)
    (free_inherited : ∀ edge : (OutT).BottomEnd, edge ≠ freeBottom →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection true edge =
          generalCutBottomEndEmbedding hp ha selection original)
    (leaf_inherited : ∀ edge : (OutF).BottomEnd, edge ≠ bottomEdge →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection false edge =
          generalCutBottomEndEmbedding hp ha selection original)
    (copiedTop : ∀ {d : ℕ} (epsilon : ℝ)
      (free : Definition73AllEdgeRealAssociatedVariables d (OutT)),
      (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
      copiedBoundary data wf selection full d free ⟨topEdge, topFixed⟩ = free.1 freeBottom.1)
    (causal : ∀ {d : ℕ} (epsilon : ℝ)
      (first second : Definition73AllEdgeRealAssociatedVariables d (OutT)),
      (∀ atom, first ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
      (∀ atom, second ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
      (∀ edge : {edge : (OutT).BottomEnd // edge ≠ freeBottom},
        first.1 edge.1.1 = second.1 edge.1.1) →
      copiedBoundary data wf selection full d first ⟨bottomEdge.1, bottomFixed⟩ =
        copiedBoundary data wf selection full d second ⟨bottomEdge.1, bottomFixed⟩)
    (reverse : ∀ {d : ℕ} (epsilon : ℝ)
      (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
      (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF)),
      (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
      (∀ atom, fixed ∈ (canonicalFamily bwf atom).definition73RegularContactStateSet epsilon) →
      (∀ edge : Definition73FixedEdge (OutF),
        fixed.1 edge.val = copiedBoundary data wf selection full d free edge) →
      ∀ atom, recoverOriginalCutPair data wf selection d (free, fixed) ∈
        (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    TwoSidedCutE data wf selection full topEdge bottomEdge topFixed bottomFixed where
  freeBottom := freeBottom
  bottomSplit := bottomSplitOf full bottomFixed freeBottom_new free_inherited leaf_inherited
  readFree := fun state edge => outputState_inherited true state edge.1 _
    (embedding_bottomSplitOf_symm_inl full bottomFixed freeBottom_new free_inherited
      leaf_inherited edge)
  readLeaf := fun state edge => outputState_inherited false state edge.1 _
    (embedding_bottomSplitOf_symm_inr full bottomFixed freeBottom_new free_inherited
      leaf_inherited edge)
  recoverFree := fun free fixed edge => recover_inherited full true free fixed edge.1 _
    (embedding_bottomSplitOf_symm_inl full bottomFixed freeBottom_new free_inherited
      leaf_inherited edge)
  recoverLeaf := fun free fixed edge => recover_inherited full false free fixed edge.1 _
    (embedding_bottomSplitOf_symm_inr full bottomFixed freeBottom_new free_inherited
      leaf_inherited edge)
  copiedTop := copiedTop
  causal := causal
  reverse := reverse

end Ends

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
