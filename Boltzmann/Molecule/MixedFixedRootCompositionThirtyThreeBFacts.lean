module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBGlobal
public import Boltzmann.Molecule.MixedFixedRootCompositionDisjoint

/-!
# The bottom-end bookkeeping of a two-sided `{33B}` cut

Locked arXiv:2408.07818v3, Definition 8.12 (printed pp. 71–72).

`TwoSiteFacts` records, for the actual cut, which output bottom ends are new
and which are inherited original bottom ends, together with the
regular-contact facts used by the one-step law (`copiedTop`, `causal`,
`reverse`). `TwoSiteFacts.toCut` assembles the literal reassembly of the
parent's bottom ends from the two outputs' inherited bottom ends
(`bottomSplit`, via the existing whole-cut bottom-end sum and the inherited
bottom-end embedding) and proves the four reading identities from the
existing whole-cut phase reader and original-state recovery.

`leafBottom_new`: the leaf's fixed bottom is never an inherited original
bottom end, since a full parent has no fixed end.

Nonclaims: no measure statement; the remaining facts are produced for the
actual `{33B}` cut in a separate file.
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

section Facts

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "awf" => generalCutOutputData_wellFormed data wf selection true
local notation "bwf" => generalCutOutputData_wellFormed data wf selection false
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- The new/inherited bottom ends of a two-sided `{33B}` cut and its
regular-contact facts. -/
structure TwoSiteFacts (full : data.IsFull)
    (g : Geometry (Out data wf selection false) bwf) : Type where
  freeBottom : (OutT).BottomEnd
  freeBottom_new : ∀ original : data.incidence.BottomEnd,
    generalCutOutputBottomEndDecoder data wf selection true freeBottom ≠
      generalCutBottomEndEmbedding hp ha selection original
  free_inherited : ∀ edge : (OutT).BottomEnd, edge ≠ freeBottom →
    ∃ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection true edge =
        generalCutBottomEndEmbedding hp ha selection original
  leaf_inherited : ∀ edge : (OutF).BottomEnd, edge ≠ g.bottomEdge →
    ∃ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection false edge =
        generalCutBottomEndEmbedding hp ha selection original
  copiedTop : ∀ {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT)),
    (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    copiedBoundary data wf selection full d free ⟨g.topEdge, g.topEdge_fixed⟩ =
      free.1 freeBottom.1
  causal : ∀ {d : ℕ} (epsilon : ℝ)
    (first second : Definition73AllEdgeRealAssociatedVariables d (OutT)),
    (∀ atom, first ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ atom, second ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ edge : {edge : (OutT).BottomEnd // edge ≠ freeBottom},
      first.1 edge.1.1 = second.1 edge.1.1) →
    copiedBoundary data wf selection full d first ⟨g.bottomEdge.1, g.bottomEdge_fixed⟩ =
      copiedBoundary data wf selection full d second ⟨g.bottomEdge.1, g.bottomEdge_fixed⟩
  reverse : ∀ {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF)),
    (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ atom, fixed ∈ (canonicalFamily bwf atom).definition73RegularContactStateSet epsilon) →
    (∀ edge : Definition73FixedEdge (OutF),
      fixed.1 edge.val = copiedBoundary data wf selection full d free edge) →
    ∀ atom, recoverOriginalCutPair data wf selection d (free, fixed) ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon

/-- A full parent's inherited bottom ends are never fixed, while the leaf's
fixed bottom is fixed: it is a new end. -/
theorem leafBottom_new (full : data.IsFull) (g : Geometry (Out data wf selection false) bwf)
    (original : data.incidence.BottomEnd) :
    generalCutOutputBottomEndDecoder data wf selection false g.bottomEdge ≠
      generalCutBottomEndEmbedding hp ha selection original := by
  intro same
  have wholeFixed := (generalCutOutputEdgeEquiv_fixed_iff data wf selection false
    g.bottomEdge.1).mp g.bottomEdge_fixed
  rw [← generalCutOutputBottomEndDecoder_edge, same,
    RawIncidence.mem_fixedEndEdges] at wholeFixed
  have form := generalCutBottomEndEmbedding_form hp ha selection original
  change (generalCutIncidence hp ha selection).edgeForm
    (generalCutBottomEndEmbedding hp ha selection original).val = _ at wholeFixed
  rw [form] at wholeFixed
  exact (data.incidence.isFull_iff_no_fixedEnd).mp full original.val wholeFixed

variable {data wf selection}

/-- The inherited original bottom ends, typed in the whole cut. -/
def inheritedEmbedding :
    data.incidence.BottomEnd ↪ (generalCutData data wf selection).incidence.BottomEnd :=
  generalCutBottomEndEmbedding hp ha selection

/-- The inherited-bottom predicate on the two outputs' bottom ends. -/
def InheritedBottom (part : (OutT).BottomEnd ⊕ (OutF).BottomEnd) : Prop :=
  outputBottomSum data wf selection part ∈ Set.range (inheritedEmbedding (data := data) (wf := wf)
    (selection := selection))

theorem inheritedBottom_inl_iff {full : data.IsFull}
    {g : Geometry (Out data wf selection false) bwf} (facts : TwoSiteFacts data wf selection full g)
    (edge : (OutT).BottomEnd) :
    InheritedBottom (Sum.inl edge) ↔ edge ≠ facts.freeBottom := by
  unfold InheritedBottom
  rw [outputBottomSum_inl, Set.mem_range]
  constructor
  · rintro ⟨original, same⟩ equal
    subst equal
    exact facts.freeBottom_new original same.symm
  · intro different
    obtain ⟨original, same⟩ := facts.free_inherited edge different
    exact ⟨original, same.symm⟩

theorem inheritedBottom_inr_iff {full : data.IsFull}
    {g : Geometry (Out data wf selection false) bwf}
    (inherited : ∀ edge : (OutF).BottomEnd, edge ≠ g.bottomEdge →
      ∃ original : data.incidence.BottomEnd,
        generalCutOutputBottomEndDecoder data wf selection false edge =
          generalCutBottomEndEmbedding hp ha selection original)
    (edge : (OutF).BottomEnd) :
    InheritedBottom (Sum.inr edge) ↔ edge ≠ g.bottomEdge := by
  unfold InheritedBottom
  rw [outputBottomSum_inr, Set.mem_range]
  constructor
  · rintro ⟨original, same⟩ equal
    subst equal
    exact leafBottom_new data wf selection full g original same.symm
  · intro different
    obtain ⟨original, same⟩ := inherited edge different
    exact ⟨original, same.symm⟩

/-- Reassembly of the parent's bottom ends from both outputs' inherited
bottom ends. -/
def TwoSiteFacts.bottomSplit {full : data.IsFull}
    {g : Geometry (Out data wf selection false) bwf} (facts : TwoSiteFacts data wf selection full g) :
    data.incidence.BottomEnd ≃
      {edge : (OutT).BottomEnd // edge ≠ facts.freeBottom} ⊕
        {edge : (OutF).BottomEnd // edge ≠ g.bottomEdge} :=
  (Equiv.ofInjective (inheritedEmbedding (data := data) (wf := wf) (selection := selection))
      (inheritedEmbedding (data := data) (wf := wf) (selection := selection)).injective).trans
    ((Equiv.subtypeEquiv (p := fun whole => whole ∈
          Set.range (inheritedEmbedding (data := data) (wf := wf) (selection := selection)))
        (q := InheritedBottom (data := data) (wf := wf) (selection := selection)) (outputBottomSum data wf selection).symm
        (fun whole => by
          unfold InheritedBottom
          simp only [Equiv.apply_symm_apply])).trans
      (Equiv.subtypeSum.trans (Equiv.sumCongr
        (Equiv.subtypeEquivRight (inheritedBottom_inl_iff facts))
        (Equiv.subtypeEquivRight
          (inheritedBottom_inr_iff (full := full) facts.leaf_inherited)))))

theorem TwoSiteFacts.embedding_bottomSplit_symm_inl {full : data.IsFull}
    {g : Geometry (Out data wf selection false) bwf} (facts : TwoSiteFacts data wf selection full g)
    (edge : {edge : (OutT).BottomEnd // edge ≠ facts.freeBottom}) :
    inheritedEmbedding (facts.bottomSplit.symm (Sum.inl edge)) =
      generalCutOutputBottomEndDecoder data wf selection true edge.1 := by
  unfold TwoSiteFacts.bottomSplit
  simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl]
  rw [Equiv.apply_ofInjective_symm (inheritedEmbedding (data := data) (wf := wf)
    (selection := selection)).injective]
  rfl

theorem TwoSiteFacts.embedding_bottomSplit_symm_inr {full : data.IsFull}
    {g : Geometry (Out data wf selection false) bwf} (facts : TwoSiteFacts data wf selection full g)
    (edge : {edge : (OutF).BottomEnd // edge ≠ g.bottomEdge}) :
    inheritedEmbedding (facts.bottomSplit.symm (Sum.inr edge)) =
      generalCutOutputBottomEndDecoder data wf selection false edge.1 := by
  unfold TwoSiteFacts.bottomSplit
  simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr]
  rw [Equiv.apply_ofInjective_symm (inheritedEmbedding (data := data) (wf := wf)
    (selection := selection)).injective]
  rfl

/-- The inherited original edge of a bottom end, as an untouched edge. -/
theorem inheritedEmbedding_val (original : data.incidence.BottomEnd) :
    (inheritedEmbedding (data := data) (wf := wf) (selection := selection) original).val =
      generalCutEdgeNaming hp ha selection (Sum.inl (generalCutEndUntouched hp selection
        ⟨original.val, ((data.incidence.isBottomEnd_iff original.val).mp original.property).1⟩)) :=
  rfl

/-- An output state reads an inherited bottom end from the parent state. -/
theorem outputState_inherited {d : ℕ} (side : Bool)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : (generalCutOutputData data wf selection side).incidence.BottomEnd)
    (original : data.incidence.BottomEnd)
    (read : inheritedEmbedding original = generalCutOutputBottomEndDecoder data wf selection side edge) :
    (generalCutOutputState data wf selection side
        (generalCutOriginalState hp ha selection state)).1 edge.1 = state.1 original.val := by
  rw [generalCutOutputState_phase, ← generalCutOutputBottomEndDecoder_edge, ← read,
    inheritedEmbedding_val]
  exact generalCutPhaseReader_named_untouched hp ha selection d state.1 _

/-- The recovered parent state reads an inherited bottom end from the output
that contains it. -/
theorem recover_inherited {d : ℕ} (full : data.IsFull) (side : Bool)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (edge : (generalCutOutputData data wf selection side).incidence.BottomEnd)
    (original : data.incidence.BottomEnd)
    (read : inheritedEmbedding original = generalCutOutputBottomEndDecoder data wf selection side edge) :
    (recoverOriginalCutPair data wf selection d (free, fixed)).1 original.val =
      match side, edge with
      | true, edge => free.1 edge.1
      | false, edge => fixed.1 edge.1 := by
  let untouched := generalCutEndUntouched hp selection
    ⟨original.val, ((data.incidence.isBottomEnd_iff original.val).mp original.property).1⟩
  have nonfixed : data.incidence.edgeForm original.val ≠ .nonemptyEnd .fixed :=
    (data.incidence.isFull_iff_no_fixedEnd).mp full _
  have star : original.val ∈ data.incidence.starEdges := by
    by_contra notStar
    exact nonfixed ((data.incidence.mem_fixedEndEdges _).mp
      ((data.incidence.not_mem_starEdges_iff_mem_fixedEndEdges original.val).mp notStar))
  have named : (generalCutOutputEdgeEquiv data wf selection side edge.1).val =
      generalCutEdgeNaming hp ha selection (Sum.inl untouched) := by
    rw [← generalCutOutputBottomEndDecoder_edge, ← read, inheritedEmbedding_val]
  rw [recoverOriginalCutPair_eq_wholeOf]
  change recoverOriginalPhases hp ha selection d (wholeOf data wf selection (free, fixed)).1
    (⟨original.val, star⟩ : Definition73StarEdge data.incidence).val = _
  rw [recoverOriginalPhases_star]
  have label : (generalCutStarEdgeEquiv hp ha selection).symm ⟨original.val, star⟩ =
      generalCutStarNamedEquiv hp ha selection ⟨Sum.inl untouched, nonfixed⟩ := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (generalCutStarEdgeEquiv_untouched hp ha selection untouched nonfixed).symm
  rw [label, generalCutStarNamedEquiv_val, ← named]
  cases side with
  | true =>
      change Sum.elim free.1 fixed.1 ((generalCutOutputEdgeSumEquiv data wf selection).symm
        (generalCutOutputEdgeEquiv data wf selection true edge.1).val) = free.1 edge.1
      rw [← generalCutOutputEdgeSumEquiv_inl, Equiv.symm_apply_apply]
      rfl
  | false =>
      change Sum.elim free.1 fixed.1 ((generalCutOutputEdgeSumEquiv data wf selection).symm
        (generalCutOutputEdgeEquiv data wf selection false edge.1).val) = fixed.1 edge.1
      rw [← generalCutOutputEdgeSumEquiv_inr, Equiv.symm_apply_apply]
      rfl

/-- **Assembly of the incidence facts of the one-step law.** -/
def TwoSiteFacts.toCut {full : data.IsFull}
    {g : Geometry (Out data wf selection false) bwf} (facts : TwoSiteFacts data wf selection full g) :
    TwoSidedCut data wf selection full g where
  freeBottom := facts.freeBottom
  bottomSplit := facts.bottomSplit
  readFree := fun state edge => outputState_inherited true state edge.1 _
    (facts.embedding_bottomSplit_symm_inl edge)
  readLeaf := fun state edge => outputState_inherited false state edge.1 _
    (facts.embedding_bottomSplit_symm_inr edge)
  recoverFree := fun free fixed edge => recover_inherited full true free fixed edge.1 _
    (facts.embedding_bottomSplit_symm_inl edge)
  recoverLeaf := fun free fixed edge => recover_inherited full false free fixed edge.1 _
    (facts.embedding_bottomSplit_symm_inr edge)
  copiedTop := facts.copiedTop
  causal := facts.causal
  reverse := facts.reverse

end Facts

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
