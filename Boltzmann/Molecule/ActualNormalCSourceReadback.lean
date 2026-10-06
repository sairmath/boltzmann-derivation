module

public import Boltzmann.Molecule.ActualNormalCLineInjective
public import Boltzmann.Molecule.ActualNormalCSchedule
public import Boltzmann.Molecule.Definition814TerminalCutSchedule
public import Boltzmann.Molecule.Definition73BackwardSpectatorReconstruction

/-!
# Complete pre-last source readback for the actual normal-C free complement

The actual free schedule is the existing original-rank output schedule.
For a last omitted site, its original indices are exactly the strict prefix.
The actual old-line injection and inherited ordered presentations supply
every owner and kind identity internally. The existing backward restriction
and spectator-reconstruction theorems therefore apply to this actual cut.

The final joint integral retains the entire original live configuration,
all original bottom coordinates, and every past ordered output/signed time.
The missing C-only line remains in that original live tuple and explicitly
restores its omitted bottom phase. No restriction marginal is promoted to
a full source law: the existing every-fiber reconstruction is used first.
The scalar-one line-volume split and raw-cut/copied-fixed reader are still
separate downstream steps. This is not the whole C insertion or (9.66).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCSourceReadback

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule TerminalFixedLine
open BackwardPrefixSuccessor BackwardPrefixJoint BackwardPrefixRestriction
open BackwardSpectatorReconstruction LiveLineRestriction GrowingPrefixForwardJoint
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed source wf S true)

/-- The existing lawful output schedule, with the SAME original auxiliary
ranks. No new atom ordering or physical-clock transformation is chosen. -/
def freeSchedule (schedule : (M).Definition73AtomLinearization) :
    (Free).Definition73AtomLinearization :=
  generalCutOutputSchedule source wf S true
    (originalRankWholeCutSchedule source wf S schedule)

/-- The literal filtered-word theorem is inherited from the existing
general-cut schedule construction, including an empty free atom carrier. -/
theorem freeSchedule_word (schedule : (M).Definition73AtomLinearization) :
    List.ofFn (freeSchedule source wf site schedule).atomAt =
      GeneralCutOutputKernelComposition.generalCutFreeAtomWord source wf S
        (List.ofFn schedule.atomAt) := by
  exact generalCutOutputSchedule_free_word source wf S
    (originalRankWholeCutSchedule source wf S schedule)

private theorem free_originalRank_lt
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (atom : (Free).Atom) :
    (schedule.indexOf (generalCutOutputAtomEquiv source wf S true atom).val).val <
      (schedule.indexOf site).val := by
  let original := (generalCutOutputAtomEquiv source wf S true atom).val
  have absent : original ≠ site :=
    (Finset.mem_erase.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv source wf S true atom).property)).1
  have notLast : (schedule.indexOf original).val ≠ (schedule.indexOf site).val := by
    intro same
    exact absent (schedule.indexOf_injective (Fin.ext same))
  have bound := (schedule.indexOf original).isLt
  change (schedule.indexOf original).val < (schedule.indexOf site).val
  omega

/-- Actual free atoms are precisely the original strict-prefix indices.
The inverse decodes the original schedule at the SAME numerical position. -/
def freeIndexEquiv (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount) :
    (Free).Atom ≃ Fin (schedule.indexOf site).val where
  toFun atom := ⟨(schedule.indexOf
    (generalCutOutputAtomEquiv source wf S true atom).val).val,
      free_originalRank_lt source wf site schedule last atom⟩
  invFun position := (generalCutOutputAtomEquiv source wf S true).symm
    ⟨schedule.atomAt ⟨position.val,
      Nat.lt_trans position.isLt (schedule.indexOf site).isLt⟩, by
        apply decide_eq_true
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        intro same
        have indices := congrArg schedule.indexOf same
        rw [schedule.indexOf_atomAt] at indices
        have values := congrArg Fin.val indices
        change position.val = (schedule.indexOf site).val at values
        have bound := position.isLt
        omega⟩
  left_inv atom := by
    apply (generalCutOutputAtomEquiv source wf S true).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    exact schedule.atomAt_indexOf _
  right_inv position := by
    apply Fin.ext
    simp only [Equiv.apply_symm_apply, schedule.indexOf_atomAt]

theorem free_atomCount (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount) :
    (Free).atomCount = (schedule.indexOf site).val := by
  simpa only [Identity.card, Fintype.card_fin] using
    Fintype.card_congr (freeIndexEquiv source wf site schedule last)

/-- An actual bottom-fixed output gives a legal original last-site
schedule by C2214. No extremality premise is needed at this entry point. -/
theorem exists_bottom_schedule
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (fixedPort : (Fixed).Port)
    (fixed : (Fixed).edgeForm ((Fixed).portEdge fixedPort) = .nonemptyEnd .fixed)
    (bottom : (Fixed).portSide fixedPort = .bottom) :
    ∃ schedule : (M).Definition73AtomLinearization,
      (schedule.indexOf site).val + 1 = (M).atomCount ∧
      (Free).atomCount = (schedule.indexOf site).val := by
  obtain ⟨schedule, extreme⟩ :=
    ActualNormalCSchedule.exists_extreme_schedule source wf full site kind shape
  have last := (extreme fixedPort fixed).1 bottom
  exact ⟨schedule, last, free_atomCount source wf site schedule last⟩

/-- Strictly increasing original ranks force the existing actual free
schedule to use each original prefix index literally, not a permutation. -/
theorem freeSchedule_originalIndex
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (position : Fin (Free).atomCount) :
    (schedule.indexOf (generalCutOutputAtomEquiv source wf S true
      ((freeSchedule source wf site schedule).atomAt position)).val).val = position.val := by
  let enumerated := (freeSchedule source wf site schedule).atomAt.trans
    (freeIndexEquiv source wf site schedule last)
  have increasing : StrictMono enumerated := by
    intro first second before
    have ordered := generalCutOutputSchedule_rank_strictMono source wf S true
      (originalRankWholeCutSchedule source wf S schedule) before
    change ((schedule.indexOf (generalCutOutputAtomEquiv source wf S true
      ((freeSchedule source wf site schedule).atomAt first)).val).val : ℝ) <
      ((schedule.indexOf (generalCutOutputAtomEquiv source wf S true
        ((freeSchedule source wf site schedule).atomAt second)).val).val : ℝ) at ordered
    change (schedule.indexOf (generalCutOutputAtomEquiv source wf S true
      ((freeSchedule source wf site schedule).atomAt first)).val).val <
      (schedule.indexOf (generalCutOutputAtomEquiv source wf S true
        ((freeSchedule source wf site schedule).atomAt second)).val).val
    exact_mod_cast ordered
  let ordered : Fin (Free).atomCount ≃o Fin (schedule.indexOf site).val :=
    { toEquiv := enumerated
      map_rel_iff' := increasing.le_iff_le }
  have same : ordered = Fin.castOrderIso (free_atomCount source wf site schedule last) :=
    Subsingleton.elim _ _
  exact congrArg (fun equiv => (equiv position).val) same

theorem free_count_le (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount) :
    (Free).atomCount ≤ (M).atomCount := by
  rw [free_atomCount source wf site schedule last]
  exact Nat.le_of_lt (schedule.indexOf site).isLt

theorem freeSchedule_originalAtom
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (position : Fin (Free).atomCount) :
    (generalCutOutputAtomEquiv source wf S true
      ((freeSchedule source wf site schedule).atomAt position)).val =
        schedule.atomAt ⟨position.val, Nat.lt_of_lt_of_le position.isLt
          (free_count_le source wf site schedule last)⟩ := by
  apply schedule.indexOf_injective
  apply Fin.ext
  rw [schedule.indexOf_atomAt]
  exact freeSchedule_originalIndex source wf site schedule last position

/-- The existing presentation transports preserve the original four ports
and their order, including the mixed C/O complement. -/
def freePresentations (presentations : (M).Definition73AtomBranchPresentationFamily) :
    (Free).Definition73AtomBranchPresentationFamily :=
  generalCutOutputBranchPresentationFamily source wf S true
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
      wf.parentAcyclic S presentations)

/-- C2250's proved actual projection, now used as the line injection.
All original atom-free components remain in this same map. -/
def freeLineEmbedding
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    (Free).Line ↪ (M).Line where
  toFun := outputOldLine source wf S true
  inj' := ActualNormalCLineInjective.outputOldLine_injective source wf site full kind shape

/-- The actual line sum reads EVERY reconstructed original bottom:
the free summand uses its own bottom tuple and the sole extra coordinate
uses the retained supplied phase. Geometry is chosen before d or histories.
The extra line has the actual two free endpoints of the omitted C strand. -/
theorem exists_lineSumEquiv_history_readback
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    ∃ (p : (M).Definition73AtomBranchPresentation site)
      (equiv : (Free).Line ⊕ Unit ≃ (M).Line),
      (∀ line : (Free).Line, equiv (Sum.inl line) =
        freeLineEmbedding source wf site full kind shape line) ∧
      equiv (Sum.inr ()) = (M).lineOfEdge ((M).portEdge p.bottomSecond) ∧
      (M).edgeForm ((M).portEdge p.bottomSecond) = .nonemptyEnd .free ∧
      (M).edgeForm ((M).portEdge p.topSecond) = .nonemptyEnd .free ∧
      (M).edgesOfLine ((M).lineOfEdge ((M).portEdge p.bottomSecond)) =
        {(M).portEdge p.bottomSecond, (M).portEdge p.topSecond} ∧
      ∀ (d count : ℕ) (top : Definition73LinePhaseConfiguration d (M))
        (history : Definition73GrowingHistoryPrefix d (Free) count)
        (label : (Free).Line ⊕ Unit),
        definition73BottomEndToLinePhaseMeasurableEquiv wf.linePathWellFormed.lineEnds d
          (historyExtend (freeLineEmbedding source wf site full kind shape)
            wf.linePathWellFormed freePath count top history).1 (equiv label) =
          Sum.elim
            (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d history.1)
            (fun _ : Unit => top (equiv (Sum.inr ()))) label := by
  obtain ⟨p, equiv, retained, missing, bottomFree, topFree, fiber⟩ :=
    ActualNormalCLineInjective.exists_lineSumEquiv source wf site full kind shape
  have left (line : (Free).Line) : equiv (Sum.inl line) =
      freeLineEmbedding source wf site full kind shape line := retained line
  have omitted : equiv (Sum.inr ()) ∉
      Set.range (freeLineEmbedding source wf site full kind shape) := by
    rintro ⟨line, same⟩
    have impossible := equiv.injective ((left line).trans same)
    cases impossible
  refine ⟨p, equiv, left, missing, bottomFree, topFree, fiber, ?_⟩
  intro d count top history label
  dsimp only [historyExtend, bottomExtend]
  rw [MeasurableEquiv.apply_symm_apply]
  cases label with
  | inl line =>
      rw [left]
      exact lineExtend_retained (freeLineEmbedding source wf site full kind shape)
        top _ line
  | inr point =>
      cases point
      exact lineExtend_omitted (freeLineEmbedding source wf site full kind shape)
        top _ (equiv (Sum.inr ())) omitted

theorem free_prefix_owners
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (position : Fin (Free).atomCount) :
    let owners := actualBottomOwnerPair (freeSchedule source wf site schedule)
      (freePresentations source wf site presentations) position
    (freeLineEmbedding source wf site full kind shape owners.1,
      freeLineEmbedding source wf site full kind shape owners.2) =
      actualBottomOwnerPair schedule presentations
        ⟨position.val, Nat.lt_of_lt_of_le position.isLt
          (free_count_le source wf site schedule last)⟩ := by
  have owners := outputOldLine_originalPresentation_bottomOwners source wf S true
    presentations ((freeSchedule source wf site schedule).atomAt position)
  dsimp only at owners
  rw [freeSchedule_originalAtom source wf site schedule last] at owners
  simpa only [freeLineEmbedding, Function.Embedding.coeFn_mk,
    freePresentations, actualBottomOwnerPair] using owners

theorem free_prefix_kind
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (position : Fin (Free).atomCount) :
    (M).atomKind (schedule.atomAt ⟨position.val, Nat.lt_of_lt_of_le position.isLt
      (free_count_le source wf site schedule last)⟩) =
      (Free).atomKind ((freeSchedule source wf site schedule).atomAt position) := by
  rw [generalCutOutput_atomKind]
  change (M).atomKind (schedule.atomAt _) =
    (M).atomKind (generalCutOutputAtomEquiv source wf S true
      ((freeSchedule source wf site schedule).atomAt position)).val
  rw [freeSchedule_originalAtom source wf site schedule last]

variable {d : ℕ}

/-- Exact actual history restriction, including every stored ordered pair
and signed time. This alone is a marginal; reconstruction follows below. -/
theorem backwardPrefix_map_restrict
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d (M)) :
    (backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon
      (Free).atomCount (free_count_le source wf site schedule last) top).map
        (historyRestrict (freeLineEmbedding source wf site full kind shape)
          wf.linePathWellFormed freePath (Free).atomCount) =
      backwardPrefixKernel (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
        (lineRestrict (freeLineEmbedding source wf site full kind shape) top) := by
  refine backwardPrefixKernel_map_restrict
    (freeLineEmbedding source wf site full kind shape)
    schedule wf.linePathWellFormed presentations
    (freeSchedule source wf site schedule) freePath
    (freePresentations source wf site presentations) epsilon (Free).atomCount
    (free_count_le source wf site schedule last) le_rfl ?_ ?_ top
  · intro position
    exact free_prefix_owners source wf site full kind shape schedule last presentations position
  · intro position
    exact free_prefix_kind source wf site schedule last position

/-- The COMPLETE original backward fiber is recovered from the actual
free child's independently constructed full law. Existing every-fiber
spectator readback restores all omitted original bottoms from SAME top. -/
theorem backwardPrefix_eq_map_extend
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d (M)) :
    backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon
      (Free).atomCount (free_count_le source wf site schedule last) top =
      (backwardPrefixKernel (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
        (lineRestrict (freeLineEmbedding source wf site full kind shape) top)).map
          (historyExtend (freeLineEmbedding source wf site full kind shape)
            wf.linePathWellFormed freePath (Free).atomCount top) := by
  refine backwardPrefixKernel_eq_map_extend
    (freeLineEmbedding source wf site full kind shape)
    schedule wf.linePathWellFormed presentations
    (freeSchedule source wf site schedule) freePath
    (freePresentations source wf site presentations) epsilon (Free).atomCount
    (free_count_le source wf site schedule last) le_rfl ?_ ?_ top
  · intro position
    exact free_prefix_owners source wf site full kind shape schedule last presentations position
  · intro position
    exact free_prefix_kind source wf site schedule last position

/-- SAME arbitrary complete current-state/history test under the original
forward prefix source. The source joint law is proved internally, and the
full backward reconstruction is applied before any test is changed.
The outer original all-line volume still explicitly retains the missing
C-only phase; no independence or mass-one premise has been introduced. -/
theorem lintegral_actualPrefix_joint_eq_free_backward
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73LinePhaseConfiguration d (M) ×
      Definition73GrowingHistoryPrefix d (M) (Free).atomCount → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ history, Q
      (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
        (Free).atomCount (free_count_le source wf site schedule last) history, history)
      ∂actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
        (Free).atomCount (free_count_le source wf site schedule last)) =
      ∫⁻ top : Definition73LinePhaseConfiguration d (M), ∫⁻ history,
        Q (top, historyExtend (freeLineEmbedding source wf site full kind shape)
          wf.linePathWellFormed freePath (Free).atomCount top history)
        ∂backwardPrefixKernel (freeSchedule source wf site schedule) freePath
          (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
          (lineRestrict (freeLineEmbedding source wf site full kind shape) top) := by
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d (M))) := by
    change SigmaFinite (Measure.pi fun _ : (M).Line => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule wf.linePathWellFormed presentations epsilon (Free).atomCount
      (free_count_le source wf site schedule last)
  have graph : Measurable
      (fun history : Definition73GrowingHistoryPrefix d (M) (Free).atomCount =>
        (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
          (Free).atomCount (free_count_le source wf site schedule last) history, history)) :=
    (schedule.measurable_definition73GrowingLivePhaseReader wf.linePathWellFormed
      presentations (Free).atomCount (free_count_le source wf site schedule last)).prodMk
        measurable_id
  calc
    _ = ∫⁻ pair, Q pair
        ∂(actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
          (Free).atomCount (free_count_le source wf site schedule last)).map
          (fun history => (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed
            presentations (Free).atomCount (free_count_le source wf site schedule last)
            history, history)) := (lintegral_map hQ graph).symm
    _ = ∫⁻ pair, Q pair ∂((volume : Measure (Definition73LinePhaseConfiguration d (M))) ⊗ₘ
        backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon
          (Free).atomCount (free_count_le source wf site schedule last)) := by
      rw [actualPrefixMeasure_joint_eq_backwardPrefixKernel schedule wf.linePathWellFormed
        presentations hd he (Free).atomCount (free_count_le source wf site schedule last)]
    _ = ∫⁻ top : Definition73LinePhaseConfiguration d (M), ∫⁻ history, Q (top, history)
        ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon
          (Free).atomCount (free_count_le source wf site schedule last) top :=
      Measure.lintegral_compProd hQ
    _ = _ := by
      apply lintegral_congr
      intro top
      rw [backwardPrefix_eq_map_extend source wf site full kind shape schedule last
        presentations epsilon top]
      exact lintegral_map (hQ.comp measurable_prodMk_left)
        (measurable_historyExtend (freeLineEmbedding source wf site full kind shape)
          wf.linePathWellFormed freePath (Free).atomCount top)

end

end Boltzmann.Molecule.ActualNormalCSourceReadback
