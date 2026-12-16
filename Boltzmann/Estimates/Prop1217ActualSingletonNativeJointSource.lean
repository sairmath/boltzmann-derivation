module

public import Boltzmann.Estimates.Prop1217ActualSingletonConditionalSource

/-!
# Exact actual original joint source through any singleton native terminal

The volume-preserving actual two-line and complete native top-pair charts
align original frontier volume with native top volume and all original
spectators. The EVERY-input conditional native-source law then applies.
The native backward joint source recovers its genuine scheduled regular
measure, retaining the complete original/native joint observation.

This gives a source producer for both C and O, at every original scheduled
index and every actual complete singleton terminal. It assumes neither
fullness, extreme scheduling, a fixed-side alignment nor a source identity.
The remaining kernel is the actual original past/full-future source, not
an independent canonical fixed-tail law. Empty other terminals remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact ActualTerminalAtomPartition ActualTerminalCoordinateChart
open ActualTerminalBoundaryCausality ActualTerminalBoundaryMeasurability
open BackwardPrefixSuccessor IntermediateRegularSource RegularJointBackwardAssembly
open FixedTopLiveLineSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem measurable_terminal_read
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (d : ℕ) (terminal : TerminalComponent tree) :
    Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      terminalState tree d (definition73RestrictFixedPhase d data.incidence original.1)
        (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal) := by
  have hfixed : Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence original.1) := by
    unfold definition73RestrictFixedPhase
    fun_prop
  have hinput : Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      (definition73RestrictStarPhase d data.incidence original.1, original.2)) := by
    unfold definition73RestrictStarPhase
    fun_prop
  have hinputs := (terminalMeasurableEquiv tree d).measurable.comp hinput
  have hcurrent := (measurable_pi_apply terminal).comp hinputs
  have hboundary := ((measurable_pi_apply terminal).comp
    (measurable_terminalFixedParameters tree d)).comp (hfixed.prodMk hinputs)
  exact ((definition73StarFixedPhaseMeasurableEquiv d (terminalData tree terminal).incidence).measurable.comp
    (hcurrent.fst.prodMk hboundary)).prodMk hcurrent.snd

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (terminal : TerminalComponent tree)
  (one : (terminalData tree terminal).incidence.atomCount = 1)
  (atom : (terminalData tree terminal).incidence.Atom)
  (p : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "N" => MoleculeData.incidence (terminalData tree terminal)
local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "Native" => Definition73AllEdgeRealAssociatedVariables d N
local notation "Lines" => Definition73LinePhaseConfiguration d data.incidence
local notation "NativeLines" => Definition73LinePhaseConfiguration d N
local notation "nativePath" => MoleculeData.WellFormed.linePathWellFormed (terminalWellFormed tree terminal)
local notation "nativeSchedule" => RawIncidence.ParentAcyclic.definition73AtomLinearization
  (MoleculeData.WellFormed.parentAcyclic (terminalWellFormed tree terminal))
local notation "nativeP" => terminalPresentations tree p terminal
local notation "index" => schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
local notation "owners" => actualBottomOwnerPair schedule p index
local notation "distinct" => actualBottomOwnerPair_distinct schedule wf.linePathWellFormed p index
local notation "Rest" => Spectators d (Prod.snd owners) (Prod.fst owners)
local notation "Top" => topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
local notation "read" => fun original : State => terminalState tree d
  (definition73RestrictFixedPhase d data.incidence (Prod.fst original))
  (definition73RestrictStarPhase d data.incidence (Prod.fst original), Prod.snd original) terminal

private theorem frontier_volume (F : Lines → ℝ≥0∞) (hF : Measurable F) :
    let nativeChart := q1217ActualSingletonTopPhaseChart tree terminal one atom (nativeP atom)
    (∫⁻ live : Lines, F live) = ∫⁻ spectators : Rest, ∫⁻ top : NativeLines,
      F (Top (nativeChart top).1 spectators (nativeChart top).2) := by
  intro nativeChart
  let chart := definition73TwoLinePhaseMeasurableEquiv (d := d)
    owners.2 owners.1 (Ne.symm distinct)
  have preserving := measurePreserving_definition73TwoLinePhaseMeasurableEquiv
    (d := d) owners.2 owners.1 (Ne.symm distinct)
  letI : SigmaFinite (volume : Measure Rest) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have hchart : Measurable (fun point : (PhasePoint d × PhasePoint d) × Rest =>
      F (chart.symm point)) := hF.comp chart.symm.measurable
  calc
    _ = ∫⁻ point : (PhasePoint d × PhasePoint d) × Rest, F (chart.symm point)
        ∂(volume : Measure (PhasePoint d × PhasePoint d)).prod (volume : Measure Rest) :=
      MeasurePreserving.lintegral_map_equiv F chart.symm (preserving.symm chart)
    _ = ∫⁻ spectators : Rest, ∫⁻ pair : PhasePoint d × PhasePoint d,
        F (chart.symm (pair, spectators)) := lintegral_prod_symm _ hchart.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro spectators
      let swapChart := nativeChart.trans MeasurableEquiv.prodComm
      have nativePreserving := q1217_actual_singleton_top_phase_volume
        (d := d) tree terminal one atom (nativeP atom)
      have swapPreserving : MeasurePreserving swapChart
          (volume : Measure NativeLines) (volume : Measure (PhasePoint d × PhasePoint d)) :=
        Measure.measurePreserving_swap.comp nativePreserving
      exact MeasurePreserving.lintegral_map_equiv
        (fun pair => F (chart.symm (pair, spectators))) swapChart swapPreserving

include one in
/-- The genuine complete original/native joint source, valid for C and O
at an arbitrary scheduled index. The native measure and actual rest kernel
are constructed independently before the arbitrary measurable test. -/
theorem q1217_actual_singleton_native_joint_source
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : State × Native → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ original, Q (original, read original)
      ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
      ∫⁻ spectators : Rest, ∫⁻ native, ∫⁻ original, Q (original, native)
        ∂q1217ActualNativeRestKernel tree schedule terminal atom p nativeP epsilon
          (spectators, native)
        ∂(nativeSchedule).definition73ScheduledRegularJointMeasure nativeP epsilon := by
  let K := intermediateRegularStateKernel (d := d) schedule wf.linePathWellFormed p epsilon
    (Fin.val index + 1) (Nat.succ_le_of_lt (Fin.isLt index))
  letI : IsSFiniteKernel K := isSFiniteKernel_intermediateRegularStateKernel
    schedule wf.linePathWellFormed p epsilon (Fin.val index + 1) _
  let nativeChart := q1217ActualSingletonTopPhaseChart (d := d)
    tree terminal one atom (nativeP atom)
  let I : Lines → ℝ≥0∞ := fun live => ∫⁻ original, Q (original, read original) ∂K live
  have hOriginal : Measurable (fun original : State => Q (original, read original)) :=
    hQ.comp (measurable_id.prodMk (measurable_terminal_read tree d terminal))
  have hI : Measurable I :=
    (hOriginal.comp measurable_snd).lintegral_kernel_prod_right' (κ := K)
  have source : (∫⁻ original, Q (original, read original)
      ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) = ∫⁻ live : Lines, I live :=
    lintegral_regularJointMeasure_eq_intermediateRegularStateKernel schedule wf.linePathWellFormed
      p hd he (Fin.val index + 1) (Nat.succ_le_of_lt (Fin.isLt index))
      (hOriginal.comp measurable_snd)
  rw [source, frontier_volume tree schedule terminal one atom p I hI]
  apply lintegral_congr
  intro spectators
  let assemble := fun top : NativeLines => Top (nativeChart top).1 spectators (nativeChart top).2
  have hassemble : Measurable assemble := by
    let chart := definition73TwoLinePhaseMeasurableEquiv (d := d)
      owners.2 owners.1 (Ne.symm distinct)
    exact chart.symm.measurable.comp
      ((nativeChart.measurable.snd.prodMk nativeChart.measurable.fst).prodMk measurable_const)
  let L : Kernel (NativeLines × Native) State := K.comap
    (fun point => assemble point.1) (hassemble.comp measurable_fst)
  letI : IsSFiniteKernel L := by dsimp only [L]; infer_instance
  let T : NativeLines × Native → ℝ≥0∞ := fun point =>
    ∫⁻ original, Q (original, point.2) ∂K (assemble point.1)
  have hT : Measurable T := by
    have htest : Measurable (fun point : (NativeLines × Native) × State =>
        Q (point.2, point.1.2)) :=
      hQ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact htest.lintegral_kernel_prod_right' (κ := L)
  letI : SigmaFinite (volume : Measure NativeLines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d)
    nativeSchedule nativePath nativeP epsilon
  have hgraph : Measurable (fun native : Native =>
      ((fun line => native.1 ((nativePath).lineEnds.topEndOf line).1), native)) := by fun_prop
  have nativeSource := congrArg (fun mu : Measure (NativeLines × Native) => ∫⁻ point, T point ∂mu)
    (regularJointMeasure_top_joint_eq_backwardRegularStateKernel
      nativeSchedule nativePath nativeP hd he)
  rw [lintegral_map hT hgraph, Measure.lintegral_compProd hT] at nativeSource
  calc
    _ = ∫⁻ top : NativeLines, ∫⁻ native, T (top, native)
        ∂backwardRegularStateKernel nativeSchedule nativePath nativeP epsilon top := by
      apply lintegral_congr
      intro top
      have conditional := q1217_actual_singleton_conditional_native_source
        tree schedule terminal one atom p he (assemble top) Q
      have pair : actualTopOutputPair schedule p index (assemble top) = nativeChart top :=
        Prod.ext (topState_second _ _ _ _ _ _) (topState_first _ _ _ _ _ _)
      dsimp only at conditional
      rw [pair, nativeChart.symm_apply_apply] at conditional
      exact conditional
    _ = ∫⁻ native, T ((fun line => native.1 ((nativePath).lineEnds.topEndOf line).1), native)
        ∂(nativeSchedule).definition73ScheduledRegularJointMeasure nativeP epsilon := nativeSource.symm
    _ = _ := by
      apply lintegral_congr
      intro native
      dsimp only [T, assemble]
      rw [q1217_actual_singleton_top_phase_read]
      rfl

end

end Boltzmann.HardSphere
