module

public import Boltzmann.Molecule.Definition73GrowingPrefixForwardJoint
public import Boltzmann.Molecule.Definition73BackwardPrefixJoint
public import Boltzmann.Molecule.Definition73GrowingRegularIntegral
public import Boltzmann.Molecule.Definition73TerminalGrowingLiveTopPhase
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Actual regular all-edge/time measure from the terminal backward kernel

Locked source: Definition 7.3, Proposition 7.5 and Remark 7.7, printed
pages 64--67. The established two inverse history charts reconstruct the
ORIGINAL all-edge phases and ALL real atom times from the terminal growing
history. The existing terminal forward-kernel theorem identifies their
pushforward with the existing scheduled regular joint measure.

Transporting the proved backward-prefix JOINT law through these exact
charts retains the SAME native all-line top coordinate together with the
complete original raw state. The retained live coordinate is proved to be
the actual top-end phase reader, including atom-free lines. The resulting
backward raw-state kernel is constructed, not supplied by a conditional
measure or marginal assumption. Its total mass is not normalized.

Only the existing ALL-bottom-integrated regular measure is reconstructed.
This does not identify an unrestricted product of Delta distributions,
condition on arbitrary fixed original bottom ends, establish physical
history acceptance, or close the general source/cut measure identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RegularJointBackwardAssembly

open Classical MeasureTheory ProbabilityTheory
open GrowingPrefixForwardJoint BackwardPrefixJoint
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "History" => Definition73GrowingHistoryPrefix d M M.atomCount
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M

/-- The two EXISTING inverse coordinate charts, composed without changing
any original bottom/edge label, atom label, phase or stored real time. -/
def terminalStateMeasurableEquiv
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) : History ≃ᵐ State :=
  schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.trans
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm

theorem terminalStateMeasurableEquiv_apply
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (history : History) :
    terminalStateMeasurableEquiv schedule hpath presentations history =
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history) := rfl

/-- The terminal live reader is the literal original top-end reader of
the reconstructed raw state, for EVERY complete history, including empty
lines. This is the established genuine top-end theorem, not an alignment
premise or a statement only about a top marginal. -/
theorem terminalLive_eq_originalTop
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (history : History) :
    schedule.definition73GrowingLivePhaseReader hpath presentations M.atomCount le_rfl history =
      fun line => (terminalStateMeasurableEquiv schedule hpath presentations history).1
        (hpath.lineEnds.topEndOf line).1 := by
  have chartEq : schedule.definition73GrowingHistoryPrefixProjection le_rfl
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (terminalStateMeasurableEquiv schedule hpath presentations history)) = history := by
    change schedule.definition73GrowingHistoryTerminalMeasurableEquiv
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history))) = history
    rw [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
  have actual := schedule.definition73GrowingLivePhaseReader_terminal_of_state
    hpath presentations (terminalStateMeasurableEquiv schedule hpath presentations history)
  rw [chartEq] at actual
  exact actual

private theorem bottomVolume_ofFinite :
    (letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd;
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  have same : Fintype.ofFinite M.BottomEnd = Subtype.fintype M.IsBottomEnd :=
    Subsingleton.elim _ _
  exact congrArg (fun enumeration : Fintype M.BottomEnd =>
    (show Measure (Definition73BottomEndPhaseConfiguration d M) from
      @volume (Definition73BottomEndPhaseConfiguration d M)
        (@MeasureSpace.pi M.BottomEnd enumeration (fun _ => PhasePoint d)
          (fun _ => inferInstance)))) same

/-- The actual terminal forward source reconstructs the EXISTING regular
joint all-edge/time measure. The bottom volume is exactly the original
literal bottom carrier, with its finite enumeration explicitly reconciled. -/
theorem regularJointMeasure_eq_terminalPrefix_map
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon =
      (actualPrefixMeasure schedule hpath presentations epsilon M.atomCount le_rfl).map
        (terminalStateMeasurableEquiv schedule hpath presentations) := by
  have kernelEq :
      (schedule.definition73GrowingHistoryPrefixKernel (d := d)
        hpath presentations epsilon M.atomCount le_rfl).map
          (terminalStateMeasurableEquiv schedule hpath presentations) =
        schedule.definition73RawBottomBoundaryKernel presentations epsilon :=
    schedule.definition73GrowingHistoryPrefixKernel_terminal_map_state hpath presentations epsilon
  calc
    _ = (schedule.definition73RawBottomBoundaryKernel presentations epsilon) ∘ₘ
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
      change (schedule.definition73RawBottomBoundaryKernel presentations epsilon) ∘ₘ
          (letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd;
            (volume : Measure (Definition73BottomEndPhaseConfiguration d M))) = _
      rw [bottomVolume_ofFinite]
    _ = ((schedule.definition73GrowingHistoryPrefixKernel (d := d)
          hpath presentations epsilon M.atomCount le_rfl).map
            (terminalStateMeasurableEquiv schedule hpath presentations)) ∘ₘ
          (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
      rw [kernelEq]
    _ = _ := (Measure.map_comp _ _
      (terminalStateMeasurableEquiv schedule hpath presentations).measurable).symm

/-- Reconstruct the entire raw state from the actually constructed
terminal backward history, using the two exact inverse charts. -/
def backwardRegularStateKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel Lines State :=
  (backwardPrefixKernel schedule hpath presentations epsilon M.atomCount le_rfl).map
    (terminalStateMeasurableEquiv schedule hpath presentations)

theorem isSFiniteKernel_backwardRegularStateKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel (backwardRegularStateKernel (d := d)
      schedule hpath presentations epsilon) := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule hpath presentations epsilon M.atomCount le_rfl
  unfold backwardRegularStateKernel
  infer_instance

theorem backwardRegularStateKernel_apply
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) (top : Lines) :
    backwardRegularStateKernel schedule hpath presentations epsilon top =
      (backwardPrefixKernel schedule hpath presentations epsilon M.atomCount le_rfl top).map
        (terminalStateMeasurableEquiv schedule hpath presentations) := by
  rw [backwardRegularStateKernel,
    Kernel.map_apply _ (terminalStateMeasurableEquiv schedule hpath presentations).measurable]

/-- Exact FULL joint identity: native top-line volume followed by the
constructed backward raw-state kernel equals the SAME existing regular
measure paired with its original top-end phases. No raw state, time or
bottom label has been discarded to obtain this equality. -/
theorem regularJointMeasure_top_joint_eq_backwardRegularStateKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
      (fun state : State => ((fun line => state.1 (hpath.lineEnds.topEndOf line).1), state)) =
      (volume : Measure Lines) ⊗ₘ
        backwardRegularStateKernel schedule hpath presentations epsilon := by
  letI : SigmaFinite (volume : Measure Lines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule hpath presentations epsilon M.atomCount le_rfl
  have sourceGraph :
      (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
          (fun state : State => ((fun line => state.1 (hpath.lineEnds.topEndOf line).1), state)) =
        ((actualPrefixMeasure schedule hpath presentations epsilon M.atomCount le_rfl).map
          (fun history : History =>
            (schedule.definition73GrowingLivePhaseReader hpath presentations
              M.atomCount le_rfl history, history))).map
          (Prod.map id (terminalStateMeasurableEquiv schedule hpath presentations)) := by
    have rawGraphMeasurable : Measurable
        (fun state : State => ((fun line => state.1 (hpath.lineEnds.topEndOf line).1), state)) := by
      fun_prop
    have historyGraphMeasurable : Measurable (fun history : History =>
        (schedule.definition73GrowingLivePhaseReader hpath presentations
          M.atomCount le_rfl history, history)) :=
      (schedule.measurable_definition73GrowingLivePhaseReader
        hpath presentations M.atomCount le_rfl).prodMk measurable_id
    have jointChartMeasurable : Measurable
        (Prod.map id (terminalStateMeasurableEquiv (d := d) schedule hpath presentations) :
          Lines × History → Lines × State) :=
      measurable_id.prodMap (terminalStateMeasurableEquiv schedule hpath presentations).measurable
    rw [regularJointMeasure_eq_terminalPrefix_map schedule hpath presentations epsilon,
      Measure.map_map rawGraphMeasurable
        (terminalStateMeasurableEquiv schedule hpath presentations).measurable,
      Measure.map_map jointChartMeasurable historyGraphMeasurable]
    apply congrArg (fun reader =>
      (actualPrefixMeasure schedule hpath presentations epsilon M.atomCount le_rfl).map reader)
    funext history
    apply Prod.ext
    · exact (terminalLive_eq_originalTop schedule hpath presentations history).symm
    · rfl
  rw [sourceGraph,
    actualPrefixMeasure_joint_eq_backwardPrefixKernel schedule hpath presentations hd he
      M.atomCount le_rfl]
  exact (Measure.compProd_map
    (terminalStateMeasurableEquiv schedule hpath presentations).measurable).symm

/-- Forgetting only the duplicated top coordinate yields the exact raw
measure assembly asked for: the true terminal backward kernel mapped by
both inverse charts and then bound to native ALL-line phase volume. -/
theorem regularJointMeasure_eq_backwardRegularStateKernel_comp
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon =
      backwardRegularStateKernel schedule hpath presentations epsilon ∘ₘ
        (volume : Measure Lines) := by
  letI : SigmaFinite (volume : Measure Lines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d)
    schedule hpath presentations epsilon
  have topMeasurable : Measurable (fun state : State =>
      fun line => state.1 (hpath.lineEnds.topEndOf line).1) := by fun_prop
  have same := congrArg Measure.snd
    (regularJointMeasure_top_joint_eq_backwardRegularStateKernel
      schedule hpath presentations hd he)
  rw [Measure.snd_map_prodMk topMeasurable measurable_id'] at same
  change Measure.map id
    (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) = _ at same
  rw [Measure.map_id, Measure.snd_compProd] at same
  exact same

/-- The SAME arbitrary measurable nonnegative test of ALL original top
phases and the ENTIRE original raw state has the exact backward formula.
The two inverse charts preserve every original edge and real atom time. -/
theorem lintegral_regularJointMeasure_eq_terminalBackward
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Lines × State → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q ((fun line => state.1 (hpath.lineEnds.topEndOf line).1), state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ top : Lines, ∫⁻ history,
        Q (top, (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history))
        ∂backwardPrefixKernel schedule hpath presentations epsilon M.atomCount le_rfl top := by
  letI : SigmaFinite (volume : Measure Lines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d)
    schedule hpath presentations epsilon
  have graphMeasurable : Measurable
      (fun state : State => ((fun line => state.1 (hpath.lineEnds.topEndOf line).1), state)) := by
    fun_prop
  rw [← lintegral_map hQ graphMeasurable,
    regularJointMeasure_top_joint_eq_backwardRegularStateKernel
      schedule hpath presentations hd he,
    Measure.lintegral_compProd hQ]
  apply lintegral_congr
  intro top
  rw [backwardRegularStateKernel_apply]
  have hfixed : Measurable (fun state : State => Q (top, state)) :=
    hQ.comp measurable_prodMk_left
  exact lintegral_map hfixed
    (terminalStateMeasurableEquiv schedule hpath presentations).measurable

end

end Boltzmann.Molecule.RegularJointBackwardAssembly
