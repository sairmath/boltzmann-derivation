module

public import Boltzmann.Molecule.ActualTopCFreeBottomFiber
public import Boltzmann.Molecule.ActualNormalCFreeRawAngular

/-!
# Actual top-C source disintegration over the complete free raw source

The genuine backward-first and actual free-prefix fibers are s-finite,
so their complete measurable test can be exchanged. The actual free
prefix retains its own bottom, allowing the first backward fiber to be
read from the full free history. Binding that history to native bottom
volume and using the existing terminal chart yields the independently
defined actual free raw source. No contact mass is normalized.

The same original Q sees every restored edge, clock and earlier history.
The first reverse fiber is based on the literal free BOTTOM tuple, not
the terminal top anchor of the separate bottom-C construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCFreeRawSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCFirstSchedule ActualTopCShiftedSuffix
open ActualNormalCPhaseSplit ActualNormalCFreeRawAngular
open BackwardPrefixJoint GrowingPrefixForwardJoint RegularJointBackwardAssembly
open GrowingHistorySuffixRetention
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- The existing complete inverse free chart reads the literal bottom
tuple of the actual raw state, with all empty lines retained. -/
theorem freeHistoryOfRaw_bottom {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    (freeHistoryOfRaw source wf site schedule presentations raw).1 =
      definition73BottomEndPhaseRestriction raw.1 := rfl

/-- Restore the complete original raw state around the actual free raw
history and the genuine earlier history, without a marginal replacement. -/
def restoreRaw {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier
    (freeHistoryOfRaw source wf site schedule presentations raw)

private theorem measurable_restore
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (fun pair : Definition73GrowingHistoryPrefix d (M) 1 ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
        ActualTopCSourceSuffix.restore source wf site schedule first presentations pair.1 pair.2) :=
  (terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations).measurable.comp
    ((measurable_definition73GrowingHistoryTruncation _).comp
      (measurable_prependHistory source wf site (Free).atomCount))

theorem measurable_restoreRaw
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (fun pair : Definition73GrowingHistoryPrefix d (M) 1 ×
      Definition73AllEdgeRealAssociatedVariables d (Free) =>
        restoreRaw source wf site schedule first presentations pair.1 pair.2) :=
  (measurable_restore source wf site schedule first presentations).comp
    (measurable_fst.prodMk
      ((measurable_freeHistoryOfRaw source wf site schedule presentations).comp measurable_snd))

/-- The equality is produced by the actual free kernel, including a free
molecule with no atoms. It is not obtained by restricting ambient AE. -/
private theorem ae_freePrefix_bottom {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ (Free).atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) :
    ∀ᵐ history ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon count bound bottom,
      history.1 = bottom := by
  letI : StandardBorelSpace (PhasePoint d) := inferInstance
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d (Free)) :=
    StandardBorelSpace.pi_countable
  revert bound
  induction count with
  | zero =>
      intro bound
      rw [(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel_zero,
        Kernel.deterministic_apply]
      exact (ae_dirac_iff
        (measurableSet_eq_fun measurable_fst measurable_const)).mpr rfl
  | succ count ih =>
      intro bound
      rw [(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel_succ]
      apply Kernel.ae_comp_of_ae_ae
        (measurableSet_eq_fun measurable_fst measurable_const)
      filter_upwards [ih (by omega)] with middle retainedBottom
      filter_upwards [ae_growingHistoryStepKernel_truncate
        (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) ⟨count, by omega⟩ epsilon
        (Nat.zero_le count) middle] with later retainedPrefix
      exact (congrArg Prod.fst retainedPrefix).trans retainedBottom

private theorem lintegral_actualFreePrefix {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {H : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ history, H history ∂actualPrefixMeasure
      (freeSchedule source wf site schedule) freePath
      (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl) =
      ∫⁻ bottom : Definition73BottomEndPhaseConfiguration d (Free), ∫⁻ history, H history
        ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
          freePath (freePresentations source wf site presentations) epsilon
          (Free).atomCount le_rfl bottom ∂volume := by
  let K : Kernel (Definition73BottomEndPhaseConfiguration d (Free))
      (Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :=
    (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  letI : IsSFiniteKernel K :=
    (freeSchedule source wf site schedule).isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d (Free))) := by
    change SigmaFinite (Measure.pi fun _ : (Free).BottomEnd => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  change (∫⁻ history, H history ∂K ∘ₘ volume) = _
  rw [← Measure.snd_compProd, Measure.snd, lintegral_map hH measurable_snd]
  exact Measure.lintegral_compProd (hH.comp measurable_snd)

private theorem lintegral_freeRaw_history {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {H : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ raw, H (freeHistoryOfRaw source wf site schedule presentations raw)
      ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
        (freePresentations source wf site presentations) epsilon) =
      ∫⁻ history, H history ∂actualPrefixMeasure
        (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl := by
  rw [regularJointMeasure_eq_terminalPrefix_map
    (freeSchedule source wf site schedule) freePath (freePresentations source wf site presentations)]
  refine (lintegral_map
      (hH.comp (measurable_freeHistoryOfRaw source wf site schedule presentations))
      (terminalStateMeasurableEquiv (freeSchedule source wf site schedule) freePath
      (freePresentations source wf site presentations)).measurable).trans ?_
  apply lintegral_congr
  intro history
  exact congrArg H (freeHistoryOfRaw_decode source wf site schedule presentations history)

private def historyPairing
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞) (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) : ℝ≥0∞ :=
  ∫⁻ earlier, Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations
    earlier history)
    ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
      (by have := (schedule.indexOf site).isLt; omega)
      (assembleLive source wf site full kind shape
        (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d history.1) phase)

private theorem measurable_historyPairing
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q)
    (phase : PhasePoint d) :
    Measurable (historyPairing source wf site full kind shape schedule first presentations
      epsilon Q phase) := by
  let First := Definition73GrowingHistoryPrefix d (M) 1
  let Last := Definition73GrowingHistoryPrefix d (Free) (Free).atomCount
  let Bottom := Definition73BottomEndPhaseConfiguration d (Free)
  let backward : Kernel (Definition73LinePhaseConfiguration d (M)) First :=
    backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
      (by have := (schedule.indexOf site).isLt; omega)
  letI : IsSFiniteKernel backward := isSFiniteKernel_backwardPrefixKernel
    schedule wf.linePathWellFormed presentations epsilon 1
      (by have := (schedule.indexOf site).isLt; omega)
  let A : Bottom → Definition73LinePhaseConfiguration d (M) := fun bottom =>
    assembleLive source wf site full kind shape
      (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase
  have hA : Measurable A :=
    (measurable_assembleLive source wf site full kind shape).comp
      (f := fun bottom : Bottom =>
        (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom, phase))
      ((definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).measurable.prodMk
        measurable_const)
  let K : Kernel Last First := backward.comap
    (fun history => A history.1) (hA.comp (f := fun history : Last => history.1) measurable_fst)
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  have htest : Measurable (fun pair : Last × First =>
      Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations pair.2 pair.1)) :=
    hQ.comp (f := fun pair : Last × First =>
        ActualTopCSourceSuffix.restore source wf site schedule first presentations pair.2 pair.1)
      ((measurable_restore source wf site schedule first presentations).comp
        (f := fun pair : Last × First => (pair.2, pair.1))
        (measurable_snd.prodMk measurable_fst))
  exact htest.lintegral_kernel_prod_right' (κ := K)

private theorem lintegral_fixedPhase_prefix
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q)
    (phase : PhasePoint d) :
    (∫⁻ bottom : Definition73BottomEndPhaseConfiguration d (Free),
      ∫⁻ earlier, ∫⁻ history,
        Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
        ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
          freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl bottom
        ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
          (by have := (schedule.indexOf site).isLt; omega)
          (assembleLive source wf site full kind shape
            (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase)
        ∂volume) =
      ∫⁻ history, historyPairing source wf site full kind shape schedule first presentations
        epsilon Q phase history ∂actualPrefixMeasure (freeSchedule source wf site schedule)
          freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl := by
  let First := Definition73GrowingHistoryPrefix d (M) 1
  let Last := Definition73GrowingHistoryPrefix d (Free) (Free).atomCount
  let Bottom := Definition73BottomEndPhaseConfiguration d (Free)
  let K : Kernel Bottom Last :=
    (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  let B : Kernel (Definition73LinePhaseConfiguration d (M)) First :=
    backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
      (by have := (schedule.indexOf site).isLt; omega)
  letI : IsSFiniteKernel K :=
    (freeSchedule source wf site schedule).isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  letI : IsSFiniteKernel B := isSFiniteKernel_backwardPrefixKernel
    schedule wf.linePathWellFormed presentations epsilon 1
      (by have := (schedule.indexOf site).isLt; omega)
  have htest : Measurable (fun pair : First × Last =>
      Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations pair.1 pair.2)) :=
    hQ.comp (measurable_restore source wf site schedule first presentations)
  rw [lintegral_actualFreePrefix source wf site schedule presentations epsilon
    (measurable_historyPairing source wf site full kind shape schedule first presentations
      epsilon hQ phase)]
  apply lintegral_congr
  intro bottom
  let live := assembleLive source wf site full kind shape
    (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase
  change (∫⁻ earlier, ∫⁻ history,
    Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
    ∂K bottom ∂B live) = _
  rw [lintegral_lintegral_swap htest.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_freePrefix_bottom source wf site schedule presentations epsilon
    (Free).atomCount le_rfl bottom] with history retained
  dsimp only [historyPairing]
  rw [retained]

private theorem lintegral_fixedPhase_raw
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q)
    (phase : PhasePoint d) :
    (∫⁻ history, historyPairing source wf site full kind shape schedule first presentations
      epsilon Q phase history ∂actualPrefixMeasure (freeSchedule source wf site schedule)
        freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl) =
      ∫⁻ raw, ∫⁻ earlier, Q (restoreRaw source wf site schedule first presentations earlier raw)
        ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
          (by have := (schedule.indexOf site).isLt; omega)
          (assembleLive source wf site full kind shape
            (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
              (definition73BottomEndPhaseRestriction raw.1)) phase)
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site presentations) epsilon := by
  rw [← lintegral_freeRaw_history source wf site schedule presentations epsilon
    (measurable_historyPairing source wf site full kind shape schedule first presentations
      epsilon hQ phase)]
  apply lintegral_congr
  intro raw
  dsimp only [historyPairing]
  rw [freeHistoryOfRaw_bottom]
  rfl

/-- Concrete complete-source consumer: native missing phase, independently
defined actual free RAW source, and the genuine unnormalized backward-first
fiber. The identical measurable Q retains the entire original history. -/
theorem lintegral_original_eq_phase_freeRaw_backward
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phase : PhasePoint d, ∫⁻ raw,
        ∫⁻ earlier, Q (restoreRaw source wf site schedule first presentations earlier raw)
          ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
            (by have := (schedule.indexOf site).isLt; omega)
            (assembleLive source wf site full kind shape
              (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
                (definition73BottomEndPhaseRestriction raw.1)) phase)
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site presentations) epsilon
          ∂volume := by
  rw [ActualTopCFreeBottomFiber.lintegral_original_eq_phase_freeBottom
    source wf site full kind shape schedule first presentations hd he hQ]
  apply lintegral_congr
  intro phase
  exact (lintegral_fixedPhase_prefix source wf site full kind shape schedule first presentations
    epsilon hQ phase).trans
      (lintegral_fixedPhase_raw source wf site full kind shape schedule first presentations
        epsilon hQ phase)

end

end Boltzmann.Molecule.ActualTopCFreeRawSource
