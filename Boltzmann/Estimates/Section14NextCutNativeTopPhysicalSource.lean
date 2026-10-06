module

public import Boltzmann.Estimates.Section14NextCutFreeNativeInput
public import Boltzmann.Estimates.Section14FirstCutBackwardPhysicalSource
public import Boltzmann.Molecule.Definition73ReverseLiveSpectatorReconstruction

/-!
# SAME full physical Q at the actual next native free input

At EACH first-R ALL-fixed tuple and both actual complementary coordinates,
1231's original next-cut source is reindexed to the SAME actual native
FREE reverse step. The complete copied tuple, true remainder input and
recovered Q remain coupled to that SAME step. This is the physical14.28 /
P6.1 / Theorem1 input needed before gluing the OWN next remainder source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutNativeTopPhysicalSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalCutSchedule
open TerminalFreeLineEmbedding TerminalFreeFixedBoundary TerminalFreeBackwardKernel TerminalFixedLineEmbedding
open TerminalFreeNativeStep BackwardSpectatorReconstruction ReverseLiveSpectatorReconstruction
open Section14FirstCutInitialPins Section14FirstCutCollisionLive
open Section14FirstCutComplementLines Section14FirstCutComplementVolume Section14FirstCutAllFixedSource
open Section14NextCutAllFixedSource Section14NextCutOtherVolume Section14NextCutFreeNativeInput
open Section14FirstCutBackwardPhysicalSource GeneralCutRawStateRecovery
open BackwardPrefixSuccessor RegularJointBackwardAssembly LiveLineRestriction
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem measurable_lintegral_pair_comap
    {A B C X : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace X]
    (kernel : Kernel C X) [IsSFiniteKernel kernel]
    (free : A → B) (hfree : Measurable free)
    (input : A → C) (hinput : Measurable input)
    {Q : B × X → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun a => ∫⁻ remainder, Q (free a, remainder) ∂kernel (input a)) := by
  let pulled : Kernel A X := kernel.comap input hinput
  have test : Measurable (fun pair : A × X => Q (free pair.1, pair.2)) :=
    hQ.comp ((hfree.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.lintegral_kernel_prod_right' (κ := pulled) test

private abbrev firstR (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData data wf {schedule.atomAt last} false

private abbrev firstRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData_wellFormed data wf {schedule.atomAt last} false

private abbrev nextRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {nextSchedule.atomAt nextLast} false

private abbrev nextFreeWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {nextSchedule.atomAt nextLast} true

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
  (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
  (nextLast : Fin (firstR data wf schedule last).incidence.atomCount)

variable {d : ℕ}

/-- EACH actual ALL-fixed first-R input retains the SAME full measurable
physical Q, with its actual next FREE reverse step outside. -/
theorem next_cut_native_top_physical_source
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextTerminal : nextLast.val + 1 = (firstR data wf schedule last).incidence.atomCount)
    (presentations : (firstR data wf schedule last).incidence.Definition73AtomBranchPresentationFamily)
    (selectedC : (firstR data wf schedule last).incidence.atomKind (nextSchedule.atomAt nextLast) = .C)
    {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence)
    (freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)))
    (other : NextOtherPhase data wf schedule last nextSchedule nextLast d)
    {Q : Definition73AllEdgeRealAssociatedVariables d (firstR data wf schedule last).incidence → ℝ≥0∞} (hQ : Measurable Q) :
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other))
    (∫⁻ state, Q state ∂backwardRegularStateKernel nextSchedule (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) presentations epsilon top) =
      ∫⁻ small,
        let step : ℝ × Definition73LinePhaseConfiguration d (firstR data wf schedule last).incidence :=
          (small.1, lineExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small.2)
        ∫⁻ remainder,
          Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d
            (terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations
              (sourceFixedTopInput data wf schedule last fixed) freeOther small, remainder))
          ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
            (firstCutLive (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast
              (firstCutStandardFixed (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations fixed top step) step.2)
        ∂actualReverseLiveKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon
          ((topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).symm
            (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal
              (sourceFixedTopInput data wf schedule last fixed), freeOther)) := by
  dsimp only
  let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other))
  let originalFixed := fixed
  let free := terminalFreeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations top
  let copied := firstCutStandardFixed (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations originalFixed top
  let input := fun step : ℝ × Definition73LinePhaseConfiguration d (firstR data wf schedule last).incidence =>
    firstCutLive (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast (copied step) step.2
  let test := fun step : ℝ × Definition73LinePhaseConfiguration d (firstR data wf schedule last).incidence =>
    ∫⁻ remainder, Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (free step, remainder))
      ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon (input step)
  have hfree : Measurable free := Measurable.of_uncurry_left
    (f := terminalFreeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations) (x := top)
    (measurable_terminalFreeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations)
  have hcopied : Measurable copied := by
    apply measurable_pi_lambda
    intro edge
    exact (measurable_pi_apply (generalCutOutputFixedEdge (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false edge)).comp
      ((measurable_generalCutFixedPhaseFromFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d originalFixed).comp
        ((measurable_definition73RestrictStarPhase d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true)))).comp (measurable_fst.comp hfree)))
  have hinput : Measurable input :=
    (measurable_firstCutLive (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast).comp (hcopied.prodMk measurable_snd)
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
  have htest : Measurable test := measurable_lintegral_pair_comap
    (backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon)
    free hfree input hinput (hQ.comp (measurable_recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d))
  have physical := next_cut_backward_physical_source data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal
    presentations selectedC he fixed ((nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other)) hQ
  dsimp only at physical
  calc
    _ = ∫⁻ step, test step
        ∂actualReverseLiveKernel nextSchedule (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) presentations nextLast epsilon top := physical
    _ = ∫⁻ small, test (stepExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small)
        ∂actualReverseLiveKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon
          (lineRestrict (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top) := by
      rw [terminalFree_actualReverseLiveKernel_eq_map_extend (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal
        presentations epsilon top]
      exact lintegral_map htest ((measurable_stepExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal)).comp measurable_prodMk_left)
    _ = _ := by
      have restricted := next_free_native_top_readback data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC
        fixed freeOther other
      change lineRestrict (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top = _ at restricted
      rw [restricted]
      apply lintegral_congr
      intro small
      have decoded := next_free_native_step_readback data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC
        presentations fixed freeOther other small.2 small.1
      change terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last fixed) freeOther small =
        free (stepExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small) at decoded
      change (∫⁻ remainder, Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d
        (free (stepExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small), remainder))
        ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
          (input (stepExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small))) = _
      rw [← decoded]
      rfl

end
end Boltzmann.Molecule.Section14NextCutNativeTopPhysicalSource
