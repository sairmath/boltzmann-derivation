module

public import Boltzmann.Molecule.ActualLiteralOAngularIntegral
public import Boltzmann.Molecule.Definition73GrowingHistorySuffixRetention

/-!
# Actual terminal O incoming/output/time in the genuine angular source

The actual terminal observation, not just its atom kind, is consumed under
the original scheduled regular joint measure. C2014 supplies its literal
ordered incoming and outgoing pair and clock almost everywhere in THAT
source. Original O regular contact identifies the two pairs. The existing
whole-source transport and C2013 then extract its original scheduled O step.
The genuine suffix retains the entire appended prefix, so inverse history
coordinates read precisely the angular pair and signed clock.

The SAME arbitrary measurable nonnegative test retains the complete decoded
original state. In particular it may contain the original literal Q_M 1_P
through the existing full-associated inverse chart; its time domain and
every original fixed/bottom/clock coordinate remain. This is an actual
source-to-angular observable identity, not support determining a measure,
an everywhere-fixed fiber claim or a full native-terminal composition claim.
Ignored draft; ROOT alone compiles and promotes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalOAngularReadback

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws
open ActualThreeOriginalAtomReadback ActualThreeOJointExtraction ActualLiteralOAngularIntegral
open RegularJointBackwardAssembly IntermediateRegularSource
open BackwardPrefixJoint BackwardPrefixSuccessor BackwardPrefixFutureJoint
open GrowingHistorySuffixFactorization GrowingHistorySuffixRetention FixedTopLiveLineSurface
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem decoded_output_suffix
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    (past : Definition73GrowingHistoryPrefix d M (Fin.val index))
    (pair : PhasePoint d × PhasePoint d) (time : ℝ) :
    ∀ᵐ future ∂growingHistorySuffixKernel schedule hpath presentations epsilon
      (Fin.val index + 1) (M.atomCount - (Fin.val index + 1))
      (by have := Fin.isLt index; omega)
      (definition73GrowingHistoryAppend (Fin.val index) (past, (pair, time))),
      (presentations (schedule.atomAt index)).kernelOutputCoordinates
        (terminalStateMeasurableEquiv schedule hpath presentations
          (terminalSuffixHistoryEquiv (Fin.val index + 1)
            (Nat.succ_le_of_lt (Fin.isLt index)) future)) = (pair, time) := by
  filter_upwards [ae_growingHistorySuffixKernel_truncate
    schedule hpath presentations epsilon (Fin.val index + 1)
    (M.atomCount - (Fin.val index + 1)) (by have := Fin.isLt index; omega)
    (definition73GrowingHistoryAppend (Fin.val index) (past, (pair, time)))] with future retained
  let history := terminalSuffixHistoryEquiv (Fin.val index + 1)
    (Nat.succ_le_of_lt (Fin.isLt index)) future
  let fullHistory := schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history
  have decoded :
      (presentations (schedule.atomAt index)).kernelOutputCoordinates
        (terminalStateMeasurableEquiv schedule hpath presentations history) =
      history.2 index := by
    have coordinate := congrFun (congrArg Prod.snd
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).apply_symm_apply
        fullHistory)) (schedule.atomAt index)
    change (presentations (schedule.atomAt index)).kernelOutputCoordinates
        (terminalStateMeasurableEquiv schedule hpath presentations history) =
      history.2 (schedule.indexOf (schedule.atomAt index)) at coordinate
    simpa only [schedule.indexOf_atomAt] using coordinate
  have truncated :
      definition73GrowingHistoryTruncation (Nat.succ_le_of_lt (Fin.isLt index)) history =
        definition73GrowingHistoryAppend (Fin.val index) (past, (pair, time)) :=
    (terminalSuffixHistoryEquiv_truncate (Fin.val index + 1)
      (Nat.succ_le_of_lt (Fin.isLt index)) future).trans retained
  have last := congrArg
    (fun h : Definition73GrowingHistoryPrefix d M (Fin.val index + 1) =>
      h.2 (Fin.last (Fin.val index))) truncated
  change history.2 index =
    (definition73GrowingHistoryAppend (Fin.val index) (past, (pair, time))).2
      (Fin.last (Fin.val index)) at last
  have lastValue : history.2 index = (pair, time) := by
    simpa only [definition73GrowingHistoryAppend, Fin.snoc_last] using last
  exact decoded.trans lastValue

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
variable (tree : CutTree data wf)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (terminal : TerminalComponent tree)
  (atom : (terminalData tree terminal).incidence.Atom)

local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "Pair" => PhasePoint d × PhasePoint d
local notation "original" => terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
local notation "index" => schedule.indexOf original
local notation "count" => Fin.val index
local notation "start" => (count + 1)
local notation "hstart" => Nat.succ_le_of_lt (Fin.isLt index)
local notation "remaining" => (data.incidence.atomCount - start)
local notation "Lines" => Definition73LinePhaseConfiguration d data.incidence
local notation "Past" => Definition73GrowingHistoryPrefix d data.incidence count
local notation "Next" => Definition73GrowingHistoryPrefix d data.incidence start
local notation "Future" => Definition73GrowingHistoryPrefix d data.incidence (start + remaining)
local notation "owners" => actualBottomOwnerPair schedule presentations index
local notation "distinct" => actualBottomOwnerPair_distinct schedule wf.linePathWellFormed presentations index
local notation "Rest" => Spectators d (Prod.snd owners) (Prod.fst owners)
local notation "Top" => topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
local notation "D" => MeasurableEquiv.trans
  (terminalSuffixHistoryEquiv (d := d) (M := data.incidence) start hstart)
  (terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations)

/-- Actual terminal incoming/output/time can be used as the angular
incoming/output/time INSIDE the SAME whole-source test. Full-state weights,
including the original literal Q_M and its measurable subcase, are retained
in W; neither past nor future source mass is removed. -/
theorem lintegral_terminal_observation_eq_O_angular
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {W : State × (Pair × (Pair × ℝ)) → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ source : State,
      let native := terminalState tree d
        (definition73RestrictFixedPhase d data.incidence source.1)
        (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal
      let presentation := terminalPresentations tree presentations terminal atom
      W (source, (presentation.incomingPhasePair native.1,
        (presentation.outgoingPhasePair native.1, native.2 atom)))
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ spectators : Rest, ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d,
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            let partner : PhasePoint d :=
              (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
            ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
              ∫⁻ past : Past,
                let history := definition73GrowingHistoryAppend count
                  (past, ((anchor, partner), time))
                ∫⁻ future : Future,
                  W (D future, ((anchor, partner), ((anchor, partner), time)))
                  ∂growingHistorySuffixKernel schedule wf.linePathWellFormed presentations epsilon
                    start remaining (by have := Fin.isLt index; omega) history
                ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon count
                  (Nat.le_of_lt (Fin.isLt index)) (Top anchor spectators partner)
            ∂HardSphere.collisionSphereMeasure d := by
  have originalKind : data.incidence.atomKind original = .O :=
    (terminalAtomSigmaEquiv_kind tree terminal atom).trans kind
  have scheduledKind : data.incidence.atomKind (schedule.atomAt index) = .O := by
    rw [schedule.atomAt_indexOf]
    exact originalKind
  let Phi : State → ℝ≥0∞ := fun source =>
    let output := (presentations original).kernelOutputCoordinates source
    W (source, (output.1, (output.1, output.2)))
  have hout : Measurable (fun source : State =>
      (presentations original).kernelOutputCoordinates source) :=
    (presentations original).measurable_kernelOutputCoordinates
  have hPhi : Measurable Phi :=
    hW.comp (measurable_id.prodMk (hout.fst.prodMk (hout.fst.prodMk hout.snd)))
  let Q : Lines × (Next × Future) → ℝ≥0∞ := fun point => Phi (D point.2.2)
  have hQ : Measurable Q :=
    (hPhi.comp (D).measurable).comp (measurable_snd.comp measurable_snd)
  calc
    _ = ∫⁻ source : State, Phi source
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
      apply lintegral_congr_ae
      filter_upwards [ae_scheduledRegularJointMeasure_terminal_atom_readback
        tree d schedule presentations epsilon,
        schedule.ae_definition73ScheduledRegularJointMeasure_contact
          wf.linePathWellFormed presentations epsilon] with source readback regular
      have actual := readback terminal atom
      have serial := (regular original).2.2
      have overlap : (presentations original).outgoingPhasePair source.1 =
          (presentations original).incomingPhasePair source.1 := by
        simpa only [originalKind, definition73SerialOutput] using serial
      simp only [Phi, RawIncidence.Definition73AtomBranchPresentation.kernelOutputCoordinates,
        actual.2.2.1, actual.2.2.2, actual.2.1, ← overlap]
    _ = ∫⁻ pair, Phi (D pair.2)
        ∂actualPrefixFutureJoint schedule wf.linePathWellFormed presentations epsilon
          start remaining (by have := Fin.isLt index; omega) :=
      scheduled_lintegral_eq_actualPrefixFuture schedule wf.linePathWellFormed presentations
        hd hepsilon start hstart hPhi
    _ = _ := by
      refine (lintegral_actualPrefixFutureJoint_O_angular schedule wf.linePathWellFormed
        presentations index scheduledKind hd hepsilon remaining
          (by have := Fin.isLt index; omega) hQ).trans ?_
      apply lintegral_congr
      intro spectators
      apply lintegral_congr
      intro anchor
      apply lintegral_congr
      intro velocity
      apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro omega
      apply congrArg (fun value : ℝ≥0∞ =>
        ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) * value)
      apply lintegral_congr
      intro past
      apply lintegral_congr_ae
      filter_upwards [decoded_output_suffix schedule wf.linePathWellFormed presentations index
        epsilon past (anchor,
          (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)) time]
          with future retained
      have actual : (presentations original).kernelOutputCoordinates (D future) =
          ((anchor,
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)), time) := by
        have readback := congrArg (fun originalAtom =>
          (presentations originalAtom).kernelOutputCoordinates (D future))
          (schedule.atomAt_indexOf original)
        exact readback.symm.trans retained
      exact congrArg (fun output : Pair × ℝ =>
        W (D future, (output.1, (output.1, output.2)))) actual

end

end Boltzmann.Molecule.ActualTerminalOAngularReadback
