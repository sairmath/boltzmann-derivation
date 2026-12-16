module

public import Boltzmann.Estimates.Section92ActualOriginalPrefixBottomEnergy
public import Boltzmann.Molecule.MixedFixedRootCompositionTwoC

/-!
# Numerical readback of the original normal-three fixed child

Use exactly the witnesses, presentation family and side of normalStepKernel.
The native child carries its own copied boundary at each complete free state.
Recovering that pair gives literal output readers, the original incoming
relative-speed norm and parent bottom energy equal to free plus partner energy.
The copied-set restriction is proved under that same native child measure.
These are the source readers needed by HUB's same-gamma numerical CPS step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualOriginalNormalThreeNumericalReadback

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutRawStateRecovery MixedFixedRootComposition ActualNativeFreeSpine
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseEmbedding
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open ReviewerP814MixedTwoNativeInsertion
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped BigOperators ENNReal

noncomputable section
attribute [local instance 900] Fintype.ofFinite

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "awf" => generalCutOutputData_wellFormed source wf S true
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

private def sideEdge {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (side : Side)
    (slot : Fin 2) : M.Edge :=
  match side with
  | .bottom => presentation.bottomEdgeAtSlot slot
  | .top => presentation.topEdgeAtSlot slot

private theorem copied_pair_readback
    (full : source.IsFull) (d : ℕ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A))
    (child : Definition73AllEdgeRealAssociatedVariables d (B))
    (copied : definition73RestrictFixedPhase d (B) child.1 =
      copiedBoundary source wf S full d free) :
    generalCutOutputState source wf S false
        (generalCutOriginalState (wf).linePathWellFormed (wf).parentAcyclic S
          (recoverOriginalCutPair source wf S d (free, child))) = child ∧
      ActualNativeKeptFreeReadback.freeReader source wf S d
        (recoverOriginalCutPair source wf S d (free, child)) = free := by
  let whole := wholeOf source wf S (free, child)
  have agree : NewFixedCopiesAgree (wf).linePathWellFormed (wf).parentAcyclic S d whole.1 := by
    apply (newFixedCopiesAgree_iff source wf S full whole).mpr
    rw [outputState_wholeOf_false, outputState_wholeOf_true]
    intro edge
    exact congrFun copied edge
  have read : generalCutOriginalState (wf).linePathWellFormed (wf).parentAcyclic S
      (recoverOriginalCutPair source wf S d (free, child)) = whole := by
    rw [recoverOriginalCutPair_eq_wholeOf]
    exact Prod.ext
      (generalCutPhaseReader_recover_of_agree (wf).linePathWellFormed (wf).parentAcyclic
        S d whole.1 agree) rfl
  constructor
  · rw [read]
    exact outputState_wholeOf_false source wf S (free, child)
  · exact ActualNativeKeptFreeReadback.freeReader_recover_of_full source wf S d
      full (free, child)

/-- The same chosen fixed-child presentation reads the original incoming
relative-speed norm at the deleted site of the recovered parent. -/
theorem actual_normal_three_incoming_relative_norm
    (full : source.IsFull) (shape : (B).PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A))
    (child : Definition73AllEdgeRealAssociatedVariables d (B))
    (copied : definition73RestrictFixedPhase d (B) child.1 =
      copiedBoundary source wf S full d free)
    (regular : ∀ atom,
      recoverOriginalCutPair source wf S d (free, child) ∈
        (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    let witnesses := ActualNormalThreeNativeSource.exists_original_eq_free_native
      deletion full shape (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
        (canonicalSchedule awf) (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed)
        (canonicalFamily awf)
    let pB := witnesses.choose_spec.choose
    let atom := witnesses.choose
    let pair := (pB atom).incomingPhasePair child.1
    let original := (canonicalFamily wf deletion.site.atom).incomingPhasePair
      (recoverOriginalCutPair source wf S d (free, child)).1
    ‖pair.1.2 - pair.2.2‖ = ‖original.1.2 - original.2.2‖ := by
  intro witnesses pB atom pair original
  let pSource := witnesses.choose_spec.choose_spec.choose
  have info := witnesses.choose_spec.choose_spec.choose_spec.choose_spec
  let parent := recoverOriginalCutPair source wf S d (free, child)
  let whole := generalCutOriginalState (wf).linePathWellFormed (wf).parentAcyclic S parent
  let pWhole := generalCutOriginalBranchPresentationFamily
    (wf).linePathWellFormed (wf).parentAcyclic S pSource
  have fixedRead := (copied_pair_readback deletion full d free child copied).1
  have diagonal := originalAffectedBondDiagonal_of_regularContact
    (wf).linePathWellFormed S d (canonicalFamily wf) epsilon parent regular
  have outputPairs := generalCutOutput_phasePairs source wf S false pWhole whole atom
  have originalPairs := generalCutOriginalBranchPresentation_phasePairs
    (wf).linePathWellFormed (wf).parentAcyclic S
    (pSource (generalCutOutputAtomEquiv source wf S false atom).val) parent.1 diagonal
  have outputRead := outputPairs.1
  rw [info.2.2.1] at outputRead
  have fixedPair := congrArg
    (fun state : Definition73AllEdgeRealAssociatedVariables d (B) =>
      (pB atom).incomingPhasePair state.1) fixedRead
  have pairRead := outputRead.trans originalPairs.1
  rw [ReviewerP814MixedTwoAnchorReadback.fixed_atom_is_deleted_site deletion atom] at pairRead
  have selectedPair : (pB atom).incomingPhasePair child.1 =
      (pSource deletion.site.atom).incomingPhasePair parent.1 := fixedPair.symm.trans pairRead
  have selectedNorm := congrArg
    (fun phases : PhasePoint d × PhasePoint d => ‖phases.1.2 - phases.2.2‖) selectedPair
  have originalNorm :
      ‖((pSource deletion.site.atom).incomingPhasePair parent.1).1.2 -
        ((pSource deletion.site.atom).incomingPhasePair parent.1).2.2‖ =
      ‖((canonicalFamily wf deletion.site.atom).incomingPhasePair parent.1).1.2 -
        ((canonicalFamily wf deletion.site.atom).incomingPhasePair parent.1).2.2‖ := by
    rcases direct_or_simultaneouslySwapped (wf).linePathWellFormed (pSource deletion.site.atom)
      (canonicalFamily wf deletion.site.atom) with direct | swapped
    · rw [incomingPhasePair_eq_of_direct direct parent.1]
    · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped parent.1]
      exact norm_sub_rev _ _
  exact selectedNorm.trans originalNorm

/-- Full parent bottom energy is exactly free bottom energy plus the
same native side's slot-one partner energy, on its copied set. -/
theorem actual_normal_three_bottom_energy_split
    (full : source.IsFull) (shape : (B).PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A))
    (child : Definition73AllEdgeRealAssociatedVariables d (B))
    (copied : definition73RestrictFixedPhase d (B) child.1 =
      copiedBoundary source wf S full d free)
    (regular : ∀ atom,
      recoverOriginalCutPair source wf S d (free, child) ∈
        (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    let witnesses := ActualNormalThreeNativeSource.exists_original_eq_free_native
      deletion full shape (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
        (canonicalSchedule awf) (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed)
        (canonicalFamily awf)
    let pB := witnesses.choose_spec.choose
    let side := witnesses.choose_spec.choose_spec.choose_spec.choose
    let atom := witnesses.choose
    (∑ edge ∈ source.incidence.bottomEndEdges,
      ‖((recoverOriginalCutPair source wf S d (free, child)).1 edge).2‖ ^ 2) =
      (∑ edge ∈ (A).bottomEndEdges, ‖(free.1 edge).2‖ ^ 2) +
        ‖(child.1 (match side with
          | .bottom => (pB atom).bottomEdgeAtSlot 1
          | .top => (pB atom).topEdgeAtSlot 1)).2‖ ^ 2 := by
  intro witnesses pB side atom
  let parent := recoverOriginalCutPair source wf S d (free, child)
  have reads := copied_pair_readback deletion full d free child copied
  have fixedRead := reads.1
  have freeRead := reads.2
  have info := witnesses.choose_spec.choose_spec.choose_spec.choose_spec
  have fixedShape : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ edge =
      sideEdge (pB atom) side 0 := by
    intro edge
    have fact := info.2.2.2.1 edge
    split at fact
    · have hs : side = .bottom := by assumption
      simpa only [sideEdge, hs] using fact
    · have hs : side = .top := by assumption
      simpa only [sideEdge, hs] using fact
  have onlyAtom (other : (B).Atom) : other = atom := by
    obtain ⟨sole, all, _degree⟩ := shape
    have same (a : (B).Atom) : a = sole :=
      Finset.mem_singleton.mp (all ▸ Finset.mem_univ a)
    exact (same other).trans (same atom).symm
  have bottomShape := OrientedTwoAtomCutCarriers.single_atom_bottom_shape
    (bwf).linePathWellFormed (bwf).parentAcyclic atom onlyAtom
      (fixed_output_no_empty source wf S) (pB atom)
  have bottoms : (B).bottomEndEdges =
      {(pB atom).bottomEdgeAtSlot 0, (pB atom).bottomEdgeAtSlot 1} := by
    ext edge
    simpa only [(B).mem_bottomEndEdges, RawIncidence.IsBottomEnd,
      Finset.mem_insert, Finset.mem_singleton] using bottomShape edge
  have fixedSet : (B).fixedEndEdges = {sideEdge (pB atom) side 0} := by
    ext edge
    simpa only [Finset.mem_singleton] using fixedShape edge
  have different : (pB atom).bottomEdgeAtSlot 0 ≠ (pB atom).bottomEdgeAtSlot 1 :=
    fun equal => (by decide : (0 : Fin 2) ≠ 1)
      ((pB atom).bottomEdgeAtSlot_injective (bwf).linePathWellFormed equal)
  have contacts := original_regular_outputs source wf S full (canonicalFamily wf)
    (canonicalFamily awf) pB epsilon parent regular
  have contact := contacts.2.1 atom
  rw [fixedRead] at contact
  have energy := ActualRegularLocalEnergy.local_energy_eq_of_regularContact
    (pB atom) epsilon child contact
  have partner :
      ((∑ edge ∈ (B).bottomEndEdges, ‖(child.1 edge).2‖ ^ 2) -
        ∑ edge ∈ (B).fixedEndEdges, ‖(child.1 edge).2‖ ^ 2) =
      ‖(child.1 (sideEdge (pB atom) side 1)).2‖ ^ 2 := by
    rw [bottoms, fixedSet, Finset.sum_pair different, Finset.sum_singleton]
    cases hside : side with
    | bottom => simp only [sideEdge]; ring
    | top => simp only [sideEdge]; linarith [energy]
  have balance := Boltzmann.Estimates.Section92ActualOriginalPrefixBottomEnergy.actual_cut_signed_end_energy_add
    source wf S d epsilon (canonicalFamily wf) parent regular
  dsimp only at balance
  rw [freeRead, fixedRead] at balance
  have sourceFixed : source.incidence.fixedEndEdges = ∅ := full
  have freeFixed : (A).fixedEndEdges = ∅ :=
    ActualGeneralFreeFullness.generalCutOutput_free_isFull source wf S full
  simp only [sourceFixed, freeFixed, Finset.sum_empty, sub_zero] at balance
  rw [partner] at balance
  exact balance.symm


/-- The literal child kernel is the original normalStepKernel's chosen side
law, and its OWN copied measure supplies both complete output readbacks. -/
theorem actual_normal_three_copied_ae_readback
    (full : source.IsFull) (shape : (B).PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A)) :
    let witnesses := ActualNormalThreeNativeSource.exists_original_eq_free_native
      deletion full shape (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
        (canonicalSchedule awf) (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed)
        (canonicalFamily awf)
    let pB := witnesses.choose_spec.choose
    let side := witnesses.choose_spec.choose_spec.choose_spec.choose
    let native := fixedSideKernel (generalCutOutputData source wf S false) bwf pB side d epsilon
    normalStepKernel deletion full shape d epsilon =
        recoveredStepKernel source wf S full d native ∧
      ∀ᵐ child ∂native (copiedBoundary source wf S full d free),
        definition73RestrictFixedPhase d (B) child.1 = copiedBoundary source wf S full d free ∧
        generalCutOutputState source wf S false
          (generalCutOriginalState (wf).linePathWellFormed (wf).parentAcyclic S
            (recoverOriginalCutPair source wf S d (free, child))) = child ∧
        ActualNativeKeptFreeReadback.freeReader source wf S d
          (recoverOriginalCutPair source wf S d (free, child)) = free := by
  intro witnesses pB side native
  constructor
  · rfl
  · let atom := witnesses.choose
    have info := witnesses.choose_spec.choose_spec.choose_spec.choose_spec
    have fixedShape : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ edge =
        sideEdge (pB atom) side 0 := by
      intro edge
      have fact := info.2.2.2.1 edge
      split at fact
      · have hs : side = .bottom := by assumption
        simpa only [sideEdge, hs] using fact
      · have hs : side = .top := by assumption
        simpa only [sideEdge, hs] using fact
    let copied := copiedBoundary source wf S full d free
    have aeCopied : ∀ᵐ child ∂native copied,
        definition73RestrictFixedPhase d (B) child.1 = copied := by
      cases hside : side with
      | bottom =>
          simp only [native, fixedSideKernel, hside, Kernel.comap_apply]
          filter_upwards [retainedFixedBottomKernel_ae_readback
            (canonicalSchedule bwf) (bwf).linePathWellFormed pB epsilon
            (fun edge => copied ⟨edge.1.val, edge.property⟩)] with child fixedRead
          funext edge
          have slot : edge.val = (pB atom).bottomEdgeAtSlot 0 := by
            simpa only [sideEdge, hside] using (fixedShape edge.val).mp edge.property
          have ends : edge.val ∈ (B).endEdges :=
            ((B).mem_endEdges edge.val).mpr
              (Or.inr (Or.inl (((B).mem_fixedEndEdges edge.val).mp edge.property)))
          have bottom : (B).IsBottomEnd edge.val :=
            ((B).isBottomEnd_iff edge.val).mpr ⟨ends, Or.inr ⟨
              (pB atom).bottomPortAtSlot 0,
              ((B).mem_portsOfEdge edge.val _).mpr slot.symm,
              (((B).mem_bottomPortsAt atom _).mp
                ((pB atom).bottomPortAtSlot_mem 0)).2⟩⟩
          exact congrFun fixedRead ⟨⟨edge.val, bottom⟩, edge.property⟩
      | top =>
          simp only [native, fixedSideKernel, hside, Kernel.comap_apply]
          filter_upwards [retainedFixedTopKernel_ae_readback
            (canonicalSchedule bwf) (bwf).linePathWellFormed pB epsilon
            (fun edge => copied ⟨edge.1.val, edge.property⟩)] with child fixedRead
          funext edge
          have slot : edge.val = (pB atom).topEdgeAtSlot 0 := by
            simpa only [sideEdge, hside] using (fixedShape edge.val).mp edge.property
          have ends : edge.val ∈ (B).endEdges :=
            ((B).mem_endEdges edge.val).mpr
              (Or.inr (Or.inl (((B).mem_fixedEndEdges edge.val).mp edge.property)))
          have top : (B).IsTopEnd edge.val :=
            ((B).isTopEnd_iff edge.val).mpr ⟨ends, Or.inr ⟨
              (pB atom).topPortAtSlot 0,
              ((B).mem_portsOfEdge edge.val _).mpr slot.symm,
              (((B).mem_topPortsAt atom _).mp
                ((pB atom).topPortAtSlot_mem 0)).2⟩⟩
          exact congrFun fixedRead ⟨⟨edge.val, top⟩, edge.property⟩
    filter_upwards [aeCopied] with child copiedRead
    exact ⟨copiedRead, copied_pair_readback deletion full d free child copiedRead⟩

end
end Boltzmann.Estimates.Section92ActualOriginalNormalThreeNumericalReadback
