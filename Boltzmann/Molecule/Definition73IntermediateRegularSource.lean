module

public import Boltzmann.Molecule.Definition73IntermediatePrefixJoint
public import Boltzmann.Molecule.Definition73BackwardPrefixReadback
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly

/-!
# Actual regular source at every intermediate original frontier

The constructed backward-prefix/future kernel is run to the original
terminal count. The equality `start + (atomCount - start) = atomCount`
is transported by an exact measurable identity of the existing history
carriers, not treated as definitional equality or a supplied measure law.

The two original inverse history charts then reconstruct ALL original
edges and ALL atom times. Literal truncation and the existing prefix
projection identify the retained intermediate live configuration with
the ACTUAL scheduled frontier edges of that reconstructed raw state.

Thus the existing scheduled regular joint measure, paired with its
actual intermediate frontier, is native all-line volume followed by a
constructed raw-state kernel. No original bottom label or past/future
time is discarded. Zero and terminal split counts are both included;
genuine fiber masses are never normalized. This concerns the existing
ALL-bottom-integrated regular source, not arbitrary fixed-end parameters,
unrestricted Delta, physical acceptance, or the global cut identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IntermediateRegularSource

open Classical MeasureTheory ProbabilityTheory
open GrowingPrefixForwardJoint RegularJointBackwardAssembly
open BackwardPrefixFutureJoint IntermediatePrefixJoint
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "History" => Definition73GrowingHistoryPrefix d M M.atomCount
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M

private def historyCountMeasurableEquiv {count total : ℕ} (same : count = total) :
    Definition73GrowingHistoryPrefix d M count ≃ᵐ
      Definition73GrowingHistoryPrefix d M total := by
  subst total
  exact MeasurableEquiv.refl _

private theorem historyCountMeasurableEquiv_truncate
    {start count total : ℕ} (same : count = total)
    (hcount : start ≤ count) (htotal : start ≤ total)
    (history : Definition73GrowingHistoryPrefix d M count) :
    definition73GrowingHistoryTruncation htotal (historyCountMeasurableEquiv same history) =
      definition73GrowingHistoryTruncation hcount history := by
  subst total
  rfl

private theorem actualPrefixMeasure_map_count
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {count total : ℕ} (same : count = total)
    (hcount : count ≤ M.atomCount) (htotal : total ≤ M.atomCount) :
    (actualPrefixMeasure (d := d)
      schedule hpath presentations epsilon count hcount).map
        (historyCountMeasurableEquiv same) =
      actualPrefixMeasure schedule hpath presentations epsilon total htotal := by
  subst total
  change Measure.map id
    (actualPrefixMeasure schedule hpath presentations epsilon count hcount) = _
  exact Measure.map_id

/-- Exact transport of the terminal-count expression to the EXISTING
terminal history carrier; every finite coordinate keeps the same index. -/
def terminalSuffixHistoryEquiv (start : ℕ) (hstart : start ≤ M.atomCount) :
    Definition73GrowingHistoryPrefix d M (start + (M.atomCount - start)) ≃ᵐ History :=
  historyCountMeasurableEquiv (Nat.add_sub_of_le hstart)

/-- The old-prefix truncation commutes with the exact terminal count
transport, including both zero and full split counts. -/
theorem terminalSuffixHistoryEquiv_truncate
    (start : ℕ) (hstart : start ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M (start + (M.atomCount - start))) :
    definition73GrowingHistoryTruncation hstart
        (terminalSuffixHistoryEquiv start hstart history) =
      definition73GrowingHistoryTruncation
        (Nat.le_add_right start (M.atomCount - start)) history :=
  historyCountMeasurableEquiv_truncate (Nat.add_sub_of_le hstart) _ _ history

/-- Construct the genuine terminal history law at an intermediate live
configuration, using the actual future and exact count transport. -/
def intermediateTerminalHistoryKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) : Kernel Lines History :=
  ((backwardPrefixFutureKernel schedule hpath presentations epsilon start
    (M.atomCount - start) (by omega)).map Prod.snd).map
      (terminalSuffixHistoryEquiv start hstart)

theorem isSFiniteKernel_intermediateTerminalHistoryKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) :
    IsSFiniteKernel (intermediateTerminalHistoryKernel (d := d)
      schedule hpath presentations epsilon start hstart) := by
  letI := isSFiniteKernel_backwardPrefixFutureKernel (d := d)
    schedule hpath presentations epsilon start (M.atomCount - start) (by omega)
  unfold intermediateTerminalHistoryKernel
  infer_instance

/-- The established intermediate joint law transported to the actual
terminal history carrier. The future is retained, not normalized away. -/
theorem actualTerminalPrefixMeasure_intermediateLive_joint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount) :
    (actualPrefixMeasure schedule hpath presentations epsilon M.atomCount le_rfl).map
      (fun history : History =>
        (schedule.definition73GrowingLivePhaseReader hpath presentations start hstart
          (definition73GrowingHistoryTruncation hstart history), history)) =
      (volume : Measure Lines) ⊗ₘ
        intermediateTerminalHistoryKernel
          schedule hpath presentations epsilon start hstart := by
  let count := start + (M.atomCount - start)
  have hcount : count ≤ M.atomCount := by dsimp [count]; omega
  let equiv := terminalSuffixHistoryEquiv (d := d) (M := M) start hstart
  let live := schedule.definition73GrowingLivePhaseReader (d := d)
    hpath presentations start hstart
  let graph := fun history : History =>
    (live (definition73GrowingHistoryTruncation hstart history), history)
  let oldGraph := fun history : Definition73GrowingHistoryPrefix d M count =>
    (live (definition73GrowingHistoryTruncation
      (Nat.le_add_right start (M.atomCount - start)) history), history)
  have hlive : Measurable live :=
    schedule.measurable_definition73GrowingLivePhaseReader hpath presentations start hstart
  have hgraph : Measurable graph :=
    (hlive.comp (measurable_definition73GrowingHistoryTruncation hstart)).prodMk measurable_id
  have hold : Measurable oldGraph :=
    (hlive.comp (measurable_definition73GrowingHistoryTruncation _)).prodMk measurable_id
  have hchart : Measurable (Prod.map id equiv :
      Lines × Definition73GrowingHistoryPrefix d M count → Lines × History) :=
    measurable_id.prodMap equiv.measurable
  have hsource :
      (actualPrefixMeasure schedule hpath presentations epsilon count hcount).map equiv =
        actualPrefixMeasure schedule hpath presentations epsilon M.atomCount le_rfl :=
    actualPrefixMeasure_map_count schedule hpath presentations epsilon
      (Nat.add_sub_of_le hstart) hcount le_rfl
  have square :
      (actualPrefixMeasure schedule hpath presentations epsilon M.atomCount le_rfl).map graph =
        ((actualPrefixMeasure schedule hpath presentations epsilon count hcount).map oldGraph).map
          (Prod.map id equiv) := by
    rw [← hsource, Measure.map_map hgraph equiv.measurable, Measure.map_map hchart hold]
    apply congrArg (fun reader =>
      (actualPrefixMeasure schedule hpath presentations epsilon count hcount).map reader)
    funext history
    apply Prod.ext
    · exact congrArg live (terminalSuffixHistoryEquiv_truncate start hstart history)
    · rfl
  letI : SigmaFinite (volume : Measure Lines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardPrefixFutureKernel (d := d)
    schedule hpath presentations epsilon start (M.atomCount - start) hcount
  change (actualPrefixMeasure schedule hpath presentations epsilon M.atomCount le_rfl).map graph = _
  rw [square]
  have joint := actualPrefixMeasure_truncatedLive_joint
    schedule hpath presentations hd he start (M.atomCount - start) hcount
  change (actualPrefixMeasure schedule hpath presentations epsilon count hcount).map oldGraph = _
    at joint
  rw [joint]
  exact (Measure.compProd_map equiv.measurable).symm

/-- The intermediate live reader of ANY complete history is the literal
original-edge frontier reader of its reconstructed raw state. -/
theorem intermediateLive_eq_originalFrontier
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (start : ℕ) (hstart : start ≤ M.atomCount) (history : History) :
    schedule.definition73GrowingLivePhaseReader hpath presentations start hstart
        (definition73GrowingHistoryTruncation hstart history) =
      fun line => (terminalStateMeasurableEquiv schedule hpath presentations history).1
        (schedule.definition73ScheduledFrontierEdges hpath presentations start hstart line) := by
  have chartEq : schedule.definition73GrowingHistoryPrefixProjection le_rfl
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (terminalStateMeasurableEquiv schedule hpath presentations history)) = history := by
    change schedule.definition73GrowingHistoryTerminalMeasurableEquiv
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history))) = history
    rw [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
  have earlier : definition73GrowingHistoryTruncation hstart history =
      schedule.definition73GrowingHistoryPrefixProjection hstart
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
          (terminalStateMeasurableEquiv schedule hpath presentations history)) := by
    calc
      _ = definition73GrowingHistoryTruncation hstart
          (schedule.definition73GrowingHistoryPrefixProjection le_rfl
            (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
              (terminalStateMeasurableEquiv schedule hpath presentations history))) :=
        congrArg (definition73GrowingHistoryTruncation hstart) chartEq.symm
      _ = _ := definition73GrowingHistoryTruncation_prefixProjection
        schedule hstart le_rfl _
  rw [earlier, schedule.definition73GrowingLivePhaseReader_prefixProjection,
    MeasurableEquiv.symm_apply_apply]

/-- Reconstruct ALL original raw coordinates from the actual backward
prefix and actual future at a supplied intermediate live configuration. -/
def intermediateRegularStateKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) : Kernel Lines State :=
  (intermediateTerminalHistoryKernel
    schedule hpath presentations epsilon start hstart).map
      (terminalStateMeasurableEquiv schedule hpath presentations)

theorem isSFiniteKernel_intermediateRegularStateKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hstart : start ≤ M.atomCount) :
    IsSFiniteKernel (intermediateRegularStateKernel (d := d)
      schedule hpath presentations epsilon start hstart) := by
  letI := isSFiniteKernel_intermediateTerminalHistoryKernel (d := d)
    schedule hpath presentations epsilon start hstart
  unfold intermediateRegularStateKernel
  infer_instance

/-- FULL raw-source joint identity at any intermediate actual frontier.
Native volume occurs only after the proved actual backward/future law;
every original raw edge and atom time remains jointly present. -/
theorem regularJointMeasure_frontier_joint_eq_intermediateRegularStateKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
      (fun state : State =>
        ((fun line => state.1
          (schedule.definition73ScheduledFrontierEdges hpath presentations start hstart line)),
          state)) =
      (volume : Measure Lines) ⊗ₘ
        intermediateRegularStateKernel schedule hpath presentations epsilon start hstart := by
  let live := schedule.definition73GrowingLivePhaseReader (d := d)
    hpath presentations start hstart
  let frontier := fun state : State => fun line => state.1
    (schedule.definition73ScheduledFrontierEdges hpath presentations start hstart line)
  have hfrontier : Measurable frontier := by fun_prop
  have hrawgraph : Measurable (fun state : State => (frontier state, state)) :=
    hfrontier.prodMk measurable_id
  have hhistory : Measurable (fun history : History =>
      (live (definition73GrowingHistoryTruncation hstart history), history)) :=
    ((schedule.measurable_definition73GrowingLivePhaseReader
      hpath presentations start hstart).comp
        (measurable_definition73GrowingHistoryTruncation hstart)).prodMk measurable_id
  have hchart : Measurable
      (Prod.map id (terminalStateMeasurableEquiv (d := d) schedule hpath presentations) :
        Lines × History → Lines × State) :=
    measurable_id.prodMap (terminalStateMeasurableEquiv schedule hpath presentations).measurable
  have square :
      (schedule.definition73ScheduledRegularJointMeasure presentations epsilon).map
          (fun state : State => (frontier state, state)) =
        ((actualPrefixMeasure schedule hpath presentations epsilon M.atomCount le_rfl).map
          (fun history : History =>
            (live (definition73GrowingHistoryTruncation hstart history), history))).map
          (Prod.map id (terminalStateMeasurableEquiv schedule hpath presentations)) := by
    rw [regularJointMeasure_eq_terminalPrefix_map schedule hpath presentations epsilon,
      Measure.map_map hrawgraph
        (terminalStateMeasurableEquiv schedule hpath presentations).measurable,
      Measure.map_map hchart hhistory]
    apply congrArg (fun reader =>
      (actualPrefixMeasure schedule hpath presentations epsilon M.atomCount le_rfl).map reader)
    funext history
    apply Prod.ext
    · exact (intermediateLive_eq_originalFrontier
        schedule hpath presentations start hstart history).symm
    · rfl
  letI : SigmaFinite (volume : Measure Lines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_intermediateTerminalHistoryKernel (d := d)
    schedule hpath presentations epsilon start hstart
  rw [square,
    actualTerminalPrefixMeasure_intermediateLive_joint
      schedule hpath presentations hd he start hstart]
  exact (Measure.compProd_map
    (terminalStateMeasurableEquiv schedule hpath presentations).measurable).symm

/-- Dropping only the duplicated frontier gives the exact original source
assembled from the constructed intermediate raw-state kernel. -/
theorem regularJointMeasure_eq_intermediateRegularStateKernel_comp
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon =
      intermediateRegularStateKernel schedule hpath presentations epsilon start hstart ∘ₘ
        (volume : Measure Lines) := by
  letI : SigmaFinite (volume : Measure Lines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_intermediateRegularStateKernel (d := d)
    schedule hpath presentations epsilon start hstart
  have hfrontier : Measurable (fun state : State => fun line => state.1
      (schedule.definition73ScheduledFrontierEdges hpath presentations start hstart line)) := by
    fun_prop
  have same := congrArg Measure.snd
    (regularJointMeasure_frontier_joint_eq_intermediateRegularStateKernel
      schedule hpath presentations hd he start hstart)
  rw [Measure.snd_map_prodMk hfrontier measurable_id'] at same
  change Measure.map id
    (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) = _ at same
  rw [Measure.map_id, Measure.snd_compProd] at same
  exact same

/-- SAME arbitrary measurable test of the actual intermediate frontier
and the entire raw state. Future contact masses are kept inside the fiber. -/
theorem lintegral_regularJointMeasure_eq_intermediateRegularStateKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount)
    {Q : Lines × State → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q
      ((fun line => state.1
        (schedule.definition73ScheduledFrontierEdges hpath presentations start hstart line)), state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ live : Lines, ∫⁻ state, Q (live, state)
        ∂intermediateRegularStateKernel
          schedule hpath presentations epsilon start hstart live := by
  letI : SigmaFinite (volume : Measure Lines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_intermediateRegularStateKernel (d := d)
    schedule hpath presentations epsilon start hstart
  have hgraph : Measurable (fun state : State =>
      ((fun line => state.1
        (schedule.definition73ScheduledFrontierEdges hpath presentations start hstart line)),
        state)) := by fun_prop
  rw [← lintegral_map hQ hgraph,
    regularJointMeasure_frontier_joint_eq_intermediateRegularStateKernel
      schedule hpath presentations hd he start hstart,
    Measure.lintegral_compProd hQ]

end

end Boltzmann.Molecule.IntermediateRegularSource
