module

public import Boltzmann.Estimates.Section14FirstCutFreeRawReadback
public import Boltzmann.Estimates.Section14FirstCutRemainderRawReadback
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery
public import Boltzmann.Estimates.Section14NextCutRemainderRawSource

/-!
# SAME original physical test in the actual first-cut backward sources

Only the actual original contact source supplies the forward raw readback.
The original fixed tuple is read from its supplied top, and the actual free
step chooses the copied tuple before the test. The entire original Q is
recovered from the actual cut pair, with all original real clocks retained.
This is the source consumer for physical14.28/P6.1/Theorem1; native original
complement-volume assembly and global estimates remain separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutBackwardPhysicalSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open TerminalCutSchedule TerminalFixedLineEmbedding TerminalFreeBackwardKernel
open TerminalFixedTopRawSurface TerminalRawChartIntegration
open BackwardPrefixJoint BackwardPrefixSuccessor BackwardPrefixReadback
open BackwardRawTopReadback FixedTopContactSupport RegularJointBackwardAssembly
open Section14FirstCutInitialPins Section14FirstCutCollisionLive
open Section14FirstCutStandardRawSource Section14FirstCutFreeRawReadback
open Section14FirstCutRemainderRawReadback GeneralCutRawStateRecovery
open Section14FirstCutAllFixedSource Section14FirstCutFixedLines Section14NextCutRemainderRawSource
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {d : ℕ}

private theorem equal_count_prefix_map {M : RawIncidence}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (source target : ℕ) (sourceBound : source ≤ M.atomCount)
    (targetBound : target ≤ M.atomCount) (same : target = source)
    (top : Definition73LinePhaseConfiguration d M) :
    (backwardPrefixKernel schedule path presentations epsilon source sourceBound top).map
      (definition73GrowingHistoryTruncation (Nat.le_of_eq same)) =
        backwardPrefixKernel schedule path presentations epsilon target targetBound top := by
  subst target
  rw [definition73GrowingHistoryTruncation_self, Measure.map_id]

private theorem nested_ae_from_map {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (κ : Kernel α β) [IsSFiniteKernel κ]
    (η : Kernel (α × β) γ) [IsSFiniteKernel η] (a : α)
    (reader : β × γ → δ) (hreader : Measurable reader)
    (mu : Measure δ) (law : ((κ ⊗ₖ η) a).map reader = mu)
    (P : δ → Prop) (hP : MeasurableSet {x | P x})
    (good : ∀ᵐ x ∂mu, P x) :
    ∀ᵐ b ∂κ a, ∀ᵐ c ∂η (a, b), P (reader (b, c)) := by
  have mapped : ∀ᵐ x ∂((κ ⊗ₖ η) a).map reader, P x := by
    rw [law]
    exact good
  exact Kernel.ae_ae_of_ae_compProd ((ae_map_iff hreader.aemeasurable hP).mp mapped)

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last
local notation "History" => Definition73GrowingHistoryPrefix d data.incidence last.val
local notation "Lines" => Definition73LinePhaseConfiguration d data.incidence
local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "Step" => ℝ × Lines

private def retainedHistory (history : History) :
    Definition73GrowingHistoryPrefix d data.incidence (Fixed).atomCount :=
  definition73GrowingHistoryTruncation
    (Nat.le_of_eq (terminalFixed_atomCount data wf schedule last hlast)) history

private theorem measurable_retainedHistory :
    Measurable (retainedHistory (d := d) data wf schedule last hlast) :=
  measurable_definition73GrowingHistoryTruncation
    (Nat.le_of_eq (terminalFixed_atomCount data wf schedule last hlast))

private def selectedRaw
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Lines) (pair : Step × History) : State :=
  terminalRawChart schedule hp presentations last hlast
    (definition73GrowingHistoryAppend last.val
      (pair.2, (actualTopOutputPair schedule presentations last top, pair.1.1)))

private theorem measurable_selectedRaw
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (top : Lines) :
    Measurable (selectedRaw data wf schedule last hlast presentations top) :=
  (terminalRawChart schedule hp presentations last hlast).measurable.comp
    ((measurable_definition73GrowingHistoryAppend last.val).comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst.fst)))

private theorem selectedRaw_retained_history
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Lines) (step : Step) (history : History) :
    let sourceBound : (Fixed).atomCount ≤ data.incidence.atomCount := by
      have size := terminalFixed_atomCount data wf schedule last hlast
      have _bound := last.isLt
      omega
    schedule.definition73GrowingHistoryPrefixProjection sourceBound
      (definition73AtomOutputHistoryMeasurableEquiv hp presentations
        (selectedRaw data wf schedule last hlast presentations top (step, history))) =
      retainedHistory data wf schedule last hlast history := by
  dsimp only
  rw [selectedRaw, terminalRawChart_coordinates]
  apply Prod.ext
  · rfl
  · funext position
    change (definition73GrowingHistoryAppend last.val
      (history, (actualTopOutputPair schedule presentations last top, step.1))).2
        (Fin.cast hlast.symm (schedule.indexOf (schedule.atomAt ⟨position.val, _⟩))) =
      history.2 ⟨position.val, _⟩
    rw [schedule.indexOf_atomAt]
    change Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
      history.2 (actualTopOutputPair schedule presentations last top, step.1)
      ((⟨position.val, by
        have size := terminalFixed_atomCount data wf schedule last hlast
        have bound := position.isLt
        omega⟩ : Fin last.val).castSucc) = _
    rw [Fin.snoc_castSucc]

private theorem original_raw_integral
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Lines) {Q : State → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂backwardRegularStateKernel schedule hp presentations epsilon top) =
      ∫⁻ step, ∫⁻ history,
        Q (selectedRaw data wf schedule last hlast presentations top (step, history))
        ∂backwardPrefixKernel schedule hp presentations epsilon last.val (Nat.le_of_lt last.isLt) step.2
        ∂actualReverseLiveKernel schedule hp presentations last epsilon top := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule hp presentations epsilon last.val (Nat.le_of_lt last.isLt)
  rw [lintegral_backwardRegularStateKernel_terminalRawChart schedule hp presentations last
    hlast epsilon top hQ, backwardPrefixKernel_succ]
  exact lintegral_backwardPrefixSuccessor schedule hp presentations last epsilon _ top
    (Q := fun pair => Q (terminalRawChart schedule hp presentations last hlast pair.2))
    (hQ.comp ((terminalRawChart schedule hp presentations last hlast).measurable.comp measurable_snd))

private theorem original_raw_joint_source
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Lines) :
    let previous := backwardPrefixKernel schedule hp presentations epsilon
      last.val (Nat.le_of_lt last.isLt)
    let joint := actualReverseLiveKernel schedule hp presentations last epsilon ⊗ₖ
      predecessorHistoryKernel last previous
    (joint top).map (selectedRaw data wf schedule last hlast presentations top) =
      backwardRegularStateKernel schedule hp presentations epsilon top := by
  dsimp only
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule hp presentations epsilon last.val (Nat.le_of_lt last.isLt)
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d) schedule hp presentations last epsilon
  letI := isSFiniteKernel_predecessorHistoryKernel last
    (backwardPrefixKernel (d := d) schedule hp presentations epsilon last.val (Nat.le_of_lt last.isLt))
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_map hQ (measurable_selectedRaw data wf schedule last hlast presentations top)]
  exact (Kernel.lintegral_compProd
    (actualReverseLiveKernel schedule hp presentations last epsilon)
    (predecessorHistoryKernel last (backwardPrefixKernel schedule hp presentations epsilon
      last.val (Nat.le_of_lt last.isLt))) top
    (f := fun pair => Q (selectedRaw data wf schedule last hlast presentations top pair))
    (hQ.comp (measurable_selectedRaw data wf schedule last hlast presentations top))).trans
      (original_raw_integral data wf schedule last hlast presentations epsilon top hQ).symm

private theorem prefix_raw_source_of_counted_source
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d (Fixed)) (live : Lines)
    (sourceLaw :
      let sourceBound : (Fixed).atomCount ≤ data.incidence.atomCount := by
        have size := terminalFixed_atomCount data wf schedule last hlast
        have _bound := last.isLt
        omega
      (backwardPrefixKernel schedule hp presentations epsilon (Fixed).atomCount sourceBound live).map
        (fun history => firstCutRawState data wf schedule last presentations (fixed, history)) =
          backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
            (firstCutLive data wf schedule last fixed live)) :
    (backwardPrefixKernel schedule hp presentations epsilon last.val
      (Nat.le_of_lt last.isLt) live).map
        (fun history => firstCutRawState data wf schedule last presentations
          (fixed, retainedHistory data wf schedule last hlast history)) =
      backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
        (firstCutLive data wf schedule last fixed live) := by
  have sourceBound : (Fixed).atomCount ≤ data.incidence.atomCount := by
    have size := terminalFixed_atomCount data wf schedule last hlast
    have _bound := last.isLt
    omega
  have hreader : Measurable (fun history : Definition73GrowingHistoryPrefix d data.incidence (Fixed).atomCount =>
      firstCutRawState data wf schedule last presentations (fixed, history)) :=
    (measurable_firstCutRawState data wf schedule last presentations).comp
      (measurable_const.prodMk measurable_id)
  rw [show (fun history : History => firstCutRawState data wf schedule last presentations
      (fixed, retainedHistory data wf schedule last hlast history)) =
      (fun history => firstCutRawState data wf schedule last presentations (fixed, history)) ∘
        retainedHistory data wf schedule last hlast from rfl,
    ← Measure.map_map hreader (measurable_retainedHistory data wf schedule last hlast)]
  have counted := equal_count_prefix_map schedule hp presentations epsilon last.val
    (Fixed).atomCount (Nat.le_of_lt last.isLt) sourceBound
    (terminalFixed_atomCount data wf schedule last hlast) live
  change (backwardPrefixKernel schedule hp presentations epsilon last.val
    (Nat.le_of_lt last.isLt) live).map (retainedHistory data wf schedule last hlast) = _ at counted
  rw [counted]
  exact sourceLaw

private theorem ae_selectedRaw_good
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (top : Lines) :
    ∀ᵐ step ∂actualReverseLiveKernel schedule hp presentations last epsilon top,
      ∀ᵐ history ∂backwardPrefixKernel schedule hp presentations epsilon
        last.val (Nat.le_of_lt last.isLt) step.2,
        (∀ atom : data.incidence.Atom,
          selectedRaw data wf schedule last hlast presentations top (step, history) ∈
            (presentations atom).definition73RegularContactStateSet epsilon) ∧
        originalTopReader hp
          (selectedRaw data wf schedule last hlast presentations top (step, history)) = top := by
  let previous := backwardPrefixKernel (d := d) schedule hp presentations epsilon
    last.val (Nat.le_of_lt last.isLt)
  let reverse := actualReverseLiveKernel (d := d) schedule hp presentations last epsilon
  let raw := selectedRaw data wf schedule last hlast presentations top
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule hp presentations epsilon last.val (Nat.le_of_lt last.isLt)
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d) schedule hp presentations last epsilon
  letI := isSFiniteKernel_predecessorHistoryKernel last previous
  let P := fun state : State =>
    (∀ atom : data.incidence.Atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
      originalTopReader hp state = top
  have hcontact : MeasurableSet {state : State |
      ∀ atom : data.incidence.Atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun atom =>
      (presentations atom).measurableSet_definition73RegularContactStateSet epsilon
  have hP : MeasurableSet {state | P state} :=
    hcontact.inter (measurableSet_eq_fun (measurable_originalTopReader hp) measurable_const)
  have sourceGood : ∀ᵐ state ∂backwardRegularStateKernel schedule hp presentations epsilon top, P state := by
    filter_upwards [backwardRegularStateKernel_ae_contact schedule hp presentations he top,
      backwardRegularStateKernel_ae_originalTop schedule hp presentations epsilon top]
      with state contact readback
    exact ⟨contact, readback⟩
  exact nested_ae_from_map reverse (predecessorHistoryKernel last previous) top raw
    (measurable_selectedRaw data wf schedule last hlast presentations top)
    (backwardRegularStateKernel schedule hp presentations epsilon top)
    (original_raw_joint_source data wf schedule last hlast presentations epsilon top)
    P hP sourceGood

private theorem selectedRaw_recovered
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Lines) (step : Step) (history : History)
    (readback : schedule.definition73GrowingLivePhaseReader hp presentations last.val
      (Nat.le_of_lt last.isLt) history = step.2)
    (contact : ∀ atom : data.incidence.Atom,
      selectedRaw data wf schedule last hlast presentations top (step, history) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (originalFixedRead : definition73RestrictFixedPhase d data.incidence
      (selectedRaw data wf schedule last hlast presentations top (step, history)).1 = originalFixed) :
    let fixed := firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step
    recoverOriginalCutPair data wf selection d
      (terminalFreeStepState data wf schedule last hlast presentations top step,
        firstCutRawState data wf schedule last presentations
          (fixed, retainedHistory data wf schedule last hlast history)) =
      selectedRaw data wf schedule last hlast presentations top (step, history) := by
  dsimp only
  let fixed := firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step
  let state := selectedRaw data wf schedule last hlast presentations top (step, history)
  have diagonal := originalAffectedBondDiagonal_of_regularContact hp selection d
    presentations epsilon state contact
  have freeRead := first_cut_free_output_eq_stepState data wf schedule last hlast presentations
    top step history readback diagonal
  change generalCutOutputState data wf selection true (generalCutOriginalState hp ha selection state) =
    terminalFreeStepState data wf schedule last hlast presentations top step at freeRead
  have copied := first_cut_actual_copied_fixed_readback data wf schedule last state
  dsimp only at copied
  rw [freeRead, originalFixedRead] at copied
  change fixed = (fun edge : Definition73FixedEdge Fixed =>
    (generalCutOutputState data wf selection false
      (generalCutOriginalState hp ha selection state)).1 edge.val) at copied
  have remainderRead := first_cut_remainder_raw_output data wf schedule last hlast presentations state diagonal
  dsimp only at remainderRead
  rw [← copied, selectedRaw_retained_history data wf schedule last hlast presentations top step history]
    at remainderRead
  have recover := recoverOriginalCutPair_read data wf selection d state
  change recoverOriginalCutPair data wf selection d
    (generalCutOutputState data wf selection true (generalCutOriginalState hp ha selection state),
      generalCutOutputState data wf selection false (generalCutOriginalState hp ha selection state)) = state
    at recover
  rw [freeRead, remainderRead] at recover
  exact recover

private theorem ae_selectedRaw_fixed_readback
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence) (top : Lines)
    (fixedRead : ∀ᵐ state ∂backwardRegularStateKernel schedule hp presentations epsilon top,
      definition73RestrictFixedPhase d data.incidence state.1 = originalFixed) :
    ∀ᵐ step ∂actualReverseLiveKernel schedule hp presentations last epsilon top,
      ∀ᵐ history ∂backwardPrefixKernel schedule hp presentations epsilon
        last.val (Nat.le_of_lt last.isLt) step.2,
        definition73RestrictFixedPhase d data.incidence
          (selectedRaw data wf schedule last hlast presentations top (step, history)).1 = originalFixed := by
  let previous := backwardPrefixKernel (d := d) schedule hp presentations epsilon
    last.val (Nat.le_of_lt last.isLt)
  let reverse := actualReverseLiveKernel (d := d) schedule hp presentations last epsilon
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule hp presentations epsilon last.val (Nat.le_of_lt last.isLt)
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d) schedule hp presentations last epsilon
  letI := isSFiniteKernel_predecessorHistoryKernel last previous
  have hread : Measurable (fun state : State => definition73RestrictFixedPhase d data.incidence state.1) := by
    exact measurable_pi_lambda _ fun edge => (measurable_pi_apply edge.val).comp measurable_fst
  exact nested_ae_from_map reverse (predecessorHistoryKernel last previous) top
    (selectedRaw data wf schedule last hlast presentations top)
    (measurable_selectedRaw data wf schedule last hlast presentations top)
    (backwardRegularStateKernel schedule hp presentations epsilon top)
    (original_raw_joint_source data wf schedule last hlast presentations epsilon top)
    (fun state => definition73RestrictFixedPhase d data.incidence state.1 = originalFixed)
    (measurableSet_eq_fun hread measurable_const) fixedRead

private theorem backward_physical_source_of_raw_source
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence) (top : Lines)
    (fixedRead : ∀ᵐ state ∂backwardRegularStateKernel schedule hp presentations epsilon top,
      definition73RestrictFixedPhase d data.incidence state.1 = originalFixed)
    (rawSource :
      let sourceBound : (Fixed).atomCount ≤ data.incidence.atomCount := by
        have size := terminalFixed_atomCount data wf schedule last hlast
        have _bound := last.isLt
        omega
      ∀ᵐ step ∂actualReverseLiveKernel schedule hp presentations last epsilon top,
        (backwardPrefixKernel schedule hp presentations epsilon (Fixed).atomCount sourceBound step.2).map
          (fun history => firstCutRawState data wf schedule last presentations
            (firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step, history)) =
          backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
            (firstCutLive data wf schedule last
              (firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step) step.2))
    {Q : State → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂backwardRegularStateKernel schedule hp presentations epsilon top) =
      ∫⁻ step, ∫⁻ remainder,
        Q (recoverOriginalCutPair data wf selection d
          (terminalFreeStepState data wf schedule last hlast presentations top step, remainder))
        ∂backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
          (firstCutLive data wf schedule last
            (firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step) step.2)
        ∂actualReverseLiveKernel schedule hp presentations last epsilon top := by
  let previous := backwardPrefixKernel (d := d) schedule hp presentations epsilon
    last.val (Nat.le_of_lt last.isLt)
  let raw := selectedRaw data wf schedule last hlast presentations top
  have goodNested := ae_selectedRaw_good data wf schedule last hlast presentations he top
  have fixedNested := ae_selectedRaw_fixed_readback data wf schedule last hlast
    presentations epsilon originalFixed top fixedRead
  rw [original_raw_integral data wf schedule last hlast presentations epsilon top hQ]
  apply lintegral_congr_ae
  filter_upwards [goodNested, fixedNested, rawSource] with step goodPast fixedPast countedSource
  let fixed := firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step
  let free := terminalFreeStepState data wf schedule last hlast presentations top step
  let reader := fun history : History => firstCutRawState data wf schedule last presentations
    (fixed, retainedHistory data wf schedule last hlast history)
  let test : Definition73AllEdgeRealAssociatedVariables d (Fixed) → ℝ≥0∞ :=
    fun remainder => Q (recoverOriginalCutPair data wf selection d (free, remainder))
  have htest : Measurable test := hQ.comp
    ((measurable_recoverOriginalCutPair data wf selection d).comp
      (measurable_const.prodMk measurable_id))
  have hreader : Measurable reader :=
    (measurable_firstCutRawState data wf schedule last presentations).comp
      (measurable_const.prodMk (measurable_retainedHistory data wf schedule last hlast))
  have source := prefix_raw_source_of_counted_source data wf schedule last hlast
    presentations epsilon fixed step.2 countedSource
  calc
    _ = ∫⁻ history, test (reader history) ∂previous step.2 := by
      apply lintegral_congr_ae
      filter_upwards [goodPast, fixedPast, backwardPrefixKernel_ae_live_readback schedule hp presentations
        epsilon last.val (Nat.le_of_lt last.isLt) step.2] with history good fixedReadback readback
      exact congrArg Q (selectedRaw_recovered data wf schedule last hlast originalFixed
        presentations epsilon top step history readback good.1 fixedReadback).symm
    _ = _ := by
      change (∫⁻ history, test (reader history) ∂previous step.2) =
        ∫⁻ remainder, test remainder
          ∂backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
            (firstCutLive data wf schedule last fixed step.2)
      rw [← source]
      exact (lintegral_map htest hreader).symm
/-- EACH supplied original top and SAME arbitrary original physical Q:
actual free step outside, genuine remainder backward source inside. The
copied tuple is chosen from the original fixed reader and SAME free step.
No caller-supplied source identity, diagonal or cut-compatibility premise. -/
theorem first_cut_backward_physical_source
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (top : Lines)
    {Q : State → ℝ≥0∞} (hQ : Measurable Q) :
    let originalFixed : Definition73FixedPhaseConfiguration d data.incidence :=
      fun edge => top (data.incidence.lineOfEdge edge.val)
    (∫⁻ state, Q state ∂backwardRegularStateKernel schedule hp presentations epsilon top) =
      ∫⁻ step, ∫⁻ remainder,
        Q (recoverOriginalCutPair data wf selection d
          (terminalFreeStepState data wf schedule last hlast presentations top step, remainder))
        ∂backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
          (firstCutLive data wf schedule last
            (firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step) step.2)
        ∂actualReverseLiveKernel schedule hp presentations last epsilon top := by
  dsimp only
  let originalFixed : Definition73FixedPhaseConfiguration d data.incidence :=
    fun edge => top (data.incidence.lineOfEdge edge.val)
  apply backward_physical_source_of_raw_source data wf schedule last hlast presentations he originalFixed top
  · filter_upwards [backwardRegularStateKernel_ae_originalTop schedule hp presentations epsilon top]
      with state topRead
    funext edge
    have read := congrFun topRead (data.incidence.lineOfEdge edge.val)
    change state.1 ((hp).lineEnds.topEndOf (data.incidence.lineOfEdge edge.val)).val = _ at read
    rw [(hp).lineEnds.topEndOf_lineOfEdge ⟨edge.val, fixedAreTop edge.val edge.property⟩] at read
    exact read
  · exact Filter.Eventually.of_forall fun step =>
      first_cut_standard_remainder_raw_source data wf schedule last hlast fixedAreTop selectedC
        presentations epsilon originalFixed top step
  · exact hQ

/-- The SAME full physical test in the actual first remainder's next cut,
at EACH supplied ALL-fixed native tuple and complementary input. Both
fixed readback and the raw-source exchange are derived in this fiber. -/
theorem next_cut_backward_physical_source
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData data wf selection false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf selection false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 = (generalCutOutputData data wf selection false).incidence.atomCount)
    (presentations : (generalCutOutputData data wf selection false).incidence.Definition73AtomBranchPresentationFamily)
    (selectedC : (generalCutOutputData data wf selection false).incidence.atomKind
      (nextSchedule.atomAt nextLast) = .C)
    {epsilon : ℝ} (he : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d (Fixed))
    (other : Section14FirstCutComplementVolume.OtherPhase data wf schedule last d)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Fixed) → ℝ≥0∞} (hQ : Measurable Q) :
    let source := generalCutOutputData data wf selection false
    let sourceWf := generalCutOutputData_wellFormed data wf selection false
    let targetWf := generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} false
    let targetSchedule := terminalOutputSchedule source sourceWf nextSchedule nextLast false
    let targetP := terminalFixedPresentations source sourceWf nextSchedule nextLast presentations
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (originalFixed, other)
    (∫⁻ state, Q state ∂backwardRegularStateKernel nextSchedule sourceWf.linePathWellFormed presentations epsilon top) =
      ∫⁻ step, ∫⁻ remainder,
        Q (recoverOriginalCutPair source sourceWf {nextSchedule.atomAt nextLast} d
          (terminalFreeStepState source sourceWf nextSchedule nextLast nextTerminal presentations top step, remainder))
        ∂backwardRegularStateKernel targetSchedule targetWf.linePathWellFormed targetP epsilon
          (firstCutLive source sourceWf nextSchedule nextLast
            (firstCutStandardFixed source sourceWf nextSchedule nextLast nextTerminal
              presentations originalFixed top step) step.2)
        ∂actualReverseLiveKernel nextSchedule sourceWf.linePathWellFormed presentations nextLast epsilon top := by
  dsimp only
  let source := generalCutOutputData data wf selection false
  let sourceWf := generalCutOutputData_wellFormed data wf selection false
  let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (originalFixed, other)
  apply backward_physical_source_of_raw_source source sourceWf nextSchedule nextLast nextTerminal
    presentations he originalFixed top
  · filter_upwards [backwardRegularStateKernel_ae_contact nextSchedule sourceWf.linePathWellFormed
        presentations he top,
      backwardRegularStateKernel_ae_originalTop nextSchedule sourceWf.linePathWellFormed
        presentations epsilon top] with state contact topRead
    funext edge
    have nativeRead := (allFixedSplit (d := d) data wf schedule last hlast fixedAreTop).apply_symm_apply
      (originalFixed, other)
    rw [allFixedSplit_apply] at nativeRead
    have edgeRead := sourceWf.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
      presentations epsilon state contact
      (remainder_fixed_same_segment_top data wf schedule last hlast fixedAreTop edge)
    exact edgeRead.trans ((congrFun topRead (source.incidence.lineOfEdge edge.val)).trans
      (congrArg (fun pair => pair.1 edge) nativeRead))
  · exact ae_next_cut_standard_remainder_raw_source data wf schedule last hlast fixedAreTop
      nextSchedule nextLast nextTerminal presentations selectedC epsilon originalFixed other
  · exact hQ

end
end Boltzmann.Molecule.Section14FirstCutBackwardPhysicalSource
