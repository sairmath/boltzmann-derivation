module

public import Boltzmann.Molecule.ActualNormalCPhaseSplit
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly
public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation

/-!
# Actual last-C transition after the complete free-prefix source

The actual co-singleton free atom count is exactly one below the original
count. Its next actual original scheduled atom is the omitted C site.
The existing forward successor and local-live input theorem append the
genuine ordered C phase/time output to the complete original prefix.
The existing terminal state chart then reconstructs all original edges
and every signed real atom time. No original raw coordinate is discarded.

C2253 supplies that COMPLETE prefix source as the actual free child's own
full forward source together with the native omitted-line phase. Applying
it to the measurable full last-step profile gives the original scheduled
raw-source integral, not merely its live marginal, for arbitrary full Q.

The actual cut/free raw reader and dependent copied-fixed parameter still
have to be identified before recognizing the retained-bottom local source.
No source/cut alignment or fixed-reader equation is assumed here. The
already proved local C source/angular laws are not redeveloped.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCLastStep

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCPhaseSplit
open GrowingPrefixForwardJoint RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem lintegral_regularJoint_eq_countPrefix
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) (same : count = M.atomCount)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ history, Q (terminalStateMeasurableEquiv schedule path presentations
        (definition73GrowingHistoryTruncation (Nat.le_of_eq same.symm) history))
        ∂actualPrefixMeasure schedule path presentations epsilon count bound := by
  subst count
  rw [definition73GrowingHistoryTruncation_self,
    regularJointMeasure_eq_terminalPrefix_map schedule path presentations epsilon]
  exact lintegral_map hQ (terminalStateMeasurableEquiv schedule path presentations).measurable

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed source wf S true)

theorem free_count_succ (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount) :
    (Free).atomCount + 1 = (M).atomCount := by
  rw [free_atomCount source wf site schedule last]
  exact last

include wf in
/-- The next index is the actual free-prefix count, not a fresh schedule. -/
def lastIndex (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount) : Fin (M).atomCount :=
  ⟨(Free).atomCount, by
    have same := free_count_succ source wf site schedule last
    omega⟩

theorem lastIndex_atom (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount) :
    schedule.atomAt (lastIndex source wf site schedule last) = site := by
  have same : lastIndex source wf site schedule last = schedule.indexOf site := by
    apply Fin.ext
    exact free_atomCount source wf site schedule last
  rw [same, schedule.atomAt_indexOf]

/-- Only the proved equal terminal count is transported; decoding uses
the existing complete original history-to-all-edge/time equivalence. -/
def terminalDecode {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d (M) ((Free).atomCount + 1)) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations
    (definition73GrowingHistoryTruncation
      (Nat.le_of_eq (free_count_succ source wf site schedule last).symm) history)

theorem measurable_terminalDecode {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (terminalDecode (d := d) source wf site schedule last presentations) :=
  (terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations).measurable.comp
    (measurable_definition73GrowingHistoryTruncation
      (Nat.le_of_eq (free_count_succ source wf site schedule last).symm))

/-- Every original bottom and every original atom's complete ordered
output/time survive the equal-count transport and terminal decoding. -/
theorem terminalDecode_history {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d (M) ((Free).atomCount + 1)) :
    definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
      (terminalDecode source wf site schedule last presentations history) =
      (history.1, fun atom => history.2
        ⟨(schedule.indexOf atom).val, Nat.lt_of_lt_of_le (schedule.indexOf atom).isLt
          (Nat.le_of_eq (free_count_succ source wf site schedule last).symm)⟩) := by
  exact (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).apply_symm_apply
    (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (definition73GrowingHistoryTruncation
        (Nat.le_of_eq (free_count_succ source wf site schedule last).symm) history))

/-- The ordered incoming pair of the ACTUAL omitted site at the supplied
complete original current configuration. No fixed-reader equality is assumed. -/
def siteInput {d : ℕ} (site : source.incidence.Atom)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (live : Definition73LinePhaseConfiguration d (M)) : PhasePoint d × PhasePoint d :=
  (live ((M).lineOfEdge ((M).portEdge (presentations site).bottomFirst)),
    live ((M).lineOfEdge ((M).portEdge (presentations site).bottomSecond)))

theorem measurable_siteInput {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (siteInput (d := d) source site presentations) := by
  exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)

/-- The original raw source is the original pre-last prefix followed by
the genuine C output/time law. This uses the actual forward successor and
actual causal/live incoming readback, not an imposed kernel correspondence. -/
theorem lintegral_regularJoint_eq_prefix_lastC {d : ℕ}
    (kind : (M).atomKind site = .C)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ history, ∫⁻ output,
        Q (terminalDecode source wf site schedule last presentations
          (definition73GrowingHistoryAppend (Free).atomCount (history, output)))
        ∂definition73PhaseTimeRegularContactKernel d .C
          (epsilon, siteInput source site presentations
            (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
              (Free).atomCount (free_count_le source wf site schedule last) history))
        ∂actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
          (Free).atomCount (free_count_le source wf site schedule last) := by
  let index := lastIndex source wf site schedule last
  have htest : Measurable (fun history =>
      Q (terminalDecode source wf site schedule last presentations history)) :=
    hQ.comp (measurable_terminalDecode source wf site schedule last presentations)
  calc
    _ = ∫⁻ history, Q (terminalDecode source wf site schedule last presentations history)
        ∂actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
          (index.val + 1) (Nat.succ_le_of_lt index.isLt) :=
      lintegral_regularJoint_eq_countPrefix schedule wf.linePathWellFormed presentations
        epsilon (index.val + 1) (Nat.succ_le_of_lt index.isLt)
        (free_count_succ source wf site schedule last) hQ
    _ = ∫⁻ history, ∫⁻ later,
        Q (terminalDecode source wf site schedule last presentations later)
        ∂schedule.definition73GrowingHistoryStepKernel wf.linePathWellFormed
          presentations index epsilon history
        ∂actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon index.val
          (Nat.le_of_lt index.isLt) := by
      rw [actualPrefixMeasure_succ]
      exact Measure.lintegral_bind
        (schedule.definition73GrowingHistoryStepKernel
          wf.linePathWellFormed presentations index epsilon).aemeasurable htest.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro history
      have appendMeasurable : Measurable
          (fun output : Definition73LocalPhaseTimeOutput d =>
            definition73GrowingHistoryAppend index.val (history, output)) :=
        (measurable_definition73GrowingHistoryAppend index.val).comp
          (measurable_const.prodMk measurable_id)
      rw [schedule.definition73GrowingHistoryStepKernel_apply]
      calc
        _ = ∫⁻ output, Q (terminalDecode source wf site schedule last presentations
            (definition73GrowingHistoryAppend index.val (history, output)))
            ∂schedule.definition73GrowingHistoryLocalKernel wf.linePathWellFormed
              presentations index epsilon history :=
          lintegral_map
            (f := fun later : Definition73GrowingHistoryPrefix d (M) ((Free).atomCount + 1) =>
              Q (terminalDecode source wf site schedule last presentations later))
            (g := fun output : Definition73LocalPhaseTimeOutput d =>
              definition73GrowingHistoryAppend index.val (history, output))
            htest appendMeasurable
        _ = _ := by
          rw [schedule.definition73GrowingHistoryLocalKernel_eq_live]
          have atomEq : schedule.atomAt index = site :=
            lastIndex_atom source wf site schedule last
          rw [atomEq, kind]
          rfl

/-- The actual original raw-source integral, retaining ALL original
edge phases and real clocks in Q, is the actual free full forward source
plus the one native missing phase and the original last C law. This is
not yet recognition of a retained fixed-child kernel at its copied tuple. -/
theorem lintegral_regularJoint_eq_free_source_lastC {d : ℕ}
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phase : PhasePoint d, ∫⁻ history, ∫⁻ output,
        Q (terminalDecode source wf site schedule last presentations
          (definition73GrowingHistoryAppend (Free).atomCount
            ((reconstructPrefix source wf site full kind shape schedule presentations
              phase history).2, output)))
        ∂definition73PhaseTimeRegularContactKernel d .C
          (epsilon, siteInput source site presentations
            (reconstructPrefix source wf site full kind shape schedule presentations
              phase history).1)
        ∂actualPrefixMeasure (freeSchedule source wf site schedule) freePath
          (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl := by
  letI : IsSFiniteKernel (definition73PhaseTimeRegularContactKernel d .C) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d .C
  let K : Kernel (Definition73LinePhaseConfiguration d (M) ×
      Definition73GrowingHistoryPrefix d (M) (Free).atomCount)
        (Definition73LocalPhaseTimeOutput d) :=
    (definition73PhaseTimeRegularContactKernel d .C).comap
      (fun pair => (epsilon, siteInput source site presentations pair.1))
      (measurable_const.prodMk
        ((measurable_siteInput (d := d) source site presentations).comp measurable_fst))
  let test : (Definition73LinePhaseConfiguration d (M) ×
      Definition73GrowingHistoryPrefix d (M) (Free).atomCount) ×
        Definition73LocalPhaseTimeOutput d → ℝ≥0∞ := fun pair =>
    Q (terminalDecode source wf site schedule last presentations
      (definition73GrowingHistoryAppend (Free).atomCount (pair.1.2, pair.2)))
  have htest : Measurable test :=
    (hQ.comp (measurable_terminalDecode (d := d) source wf site schedule last presentations)).comp
      ((measurable_definition73GrowingHistoryAppend (Free).atomCount).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let profile : Definition73LinePhaseConfiguration d (M) ×
      Definition73GrowingHistoryPrefix d (M) (Free).atomCount → ℝ≥0∞ := fun pair =>
    ∫⁻ output, test (pair, output) ∂K pair
  have hprofile : Measurable profile := htest.lintegral_kernel_prod_right' (κ := K)
  calc
    _ = ∫⁻ history, profile
        (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
          (Free).atomCount (free_count_le source wf site schedule last) history, history)
        ∂actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
          (Free).atomCount (free_count_le source wf site schedule last) :=
      lintegral_regularJoint_eq_prefix_lastC source wf site kind schedule last
        presentations epsilon hQ
    _ = _ := lintegral_actualPrefix_joint_eq_phase_free_source source wf site full kind shape
      schedule last presentations hd he hprofile

end

end Boltzmann.Molecule.ActualNormalCLastStep
