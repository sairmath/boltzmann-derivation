module

public import Boltzmann.Estimates.Section14NextCutOtherNativeInputs
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# SAME physical Q in the OWN actual next all-fixed native source

At EACH supplied first-R ALL-fixed input and actual native free step,
the standard tuple and OWN retained phase read the exact independently
constructed next ALL-fixed chart. The SAME free state chooses the copied
tuple before the OWN Other volume is integrated. This glues the actual
next remainder source required by physical14.28/P6.1/Theorem1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutNativeRemainderIntegral

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalCutSchedule
open TerminalFixedLineEmbedding TerminalFreeLineEmbedding
open TerminalFreeBackwardKernel TerminalFreeNativeStep BackwardSpectatorReconstruction
open Section14FirstCutInitialPins Section14FirstCutCollisionLive
open Section14FirstCutComplementLines Section14FirstCutComplementVolume Section14FirstCutAllFixedSource
open Section14NextCutAllFixedSource Section14NextCutOtherVolume Section14NextCutFreeNativeInput
open Section14NextCutFixedNativeInputs Section14NextCutOtherNativeInputs
open RegularJointBackwardAssembly GeneralCutRawStateRecovery
open scoped ENNReal

noncomputable section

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

variable
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (nextTerminal : nextLast.val + 1 = (firstR data wf schedule last).incidence.atomCount)
  (selectedC : (firstR data wf schedule last).incidence.atomKind (nextSchedule.atomAt nextLast) = .C)
  (presentations : (firstR data wf schedule last).incidence.Definition73AtomBranchPresentationFamily)
  {d : ℕ}

/-- The actual all-fixed native chart reads the SAME standard copied tuple
and supplied complementary volume pointwise, at each original native root. -/
theorem next_cut_all_fixed_native_chart
    (root : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence) (freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)))
    (other : NextOtherPhase data wf schedule last nextSchedule nextLast d)
    (small : Definition73LinePhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true)))) (clock : ℝ) :
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (root, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other))
    let step : ℝ × Definition73LinePhaseConfiguration d (firstR data wf schedule last).incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small)
    let fixed := firstCutStandardFixed (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations
      root top step
    nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC
        (firstCutLive (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast fixed step.2) = (fixed, other) := by
  dsimp only
  rw [nextAllFixedSplit_apply]
  apply Prod.ext
  · funext edge
    exact next_standard_all_fixed_native_readback data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC
      presentations root ((nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other)) small clock edge
  · funext line
    have read := next_standard_other_native_readback data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC
      presentations root ((nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other)) small clock line
    simpa only [MeasurableEquiv.apply_symm_apply] using read

/-- The pointwise chart inverse needed to exchange the actual Other
volume and genuine free reverse-step integral. The tuple is chosen by
the SAME full free state before either integral. -/
theorem next_cut_native_remainder_input
    (root : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence) (freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)))
    (other : NextOtherPhase data wf schedule last nextSchedule nextLast d)
    (small : Definition73LinePhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true)))) (clock : ℝ) :
    let free := terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther (clock, small)
    let fixed : Definition73FixedPhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false))) := fun edge =>
      generalCutFixedPhaseFromFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d root
        (definition73RestrictStarPhase d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) free.1)
        (generalCutOutputFixedEdge (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false edge)
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (root, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other))
    let step : ℝ × Definition73LinePhaseConfiguration d (firstR data wf schedule last).incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small)
    firstCutLive (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast
        (firstCutStandardFixed (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations
          root top step) step.2 =
      (nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC).symm (fixed, other) := by
  dsimp only
  let free := terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther (clock, small)
  let fixed : Definition73FixedPhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false))) := fun edge =>
    generalCutFixedPhaseFromFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d root
      (definition73RestrictStarPhase d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) free.1)
      (generalCutOutputFixedEdge (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false edge)
  let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (root, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other))
  let step : ℝ × Definition73LinePhaseConfiguration d (firstR data wf schedule last).incidence :=
    (clock, lineExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small)
  let standard := firstCutStandardFixed (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations
    root top step
  have freeRead := next_free_native_step_readback data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC
    presentations root freeOther other small clock
  change free = terminalFreeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations top step at freeRead
  have fixedRead : standard = fixed := by
    change (fun edge : Definition73FixedEdge (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false)) =>
      generalCutFixedPhaseFromFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d root
        (definition73RestrictStarPhase d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true)))
          (terminalFreeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations top step).1)
        (generalCutOutputFixedEdge (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false edge)) = fixed
    rw [← freeRead]
  have chart := next_cut_all_fixed_native_chart data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC
    presentations root freeOther other small clock
  change nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC
    (firstCutLive (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast standard step.2) = (standard, other) at chart
  change firstCutLive (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast standard step.2 =
    (nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC).symm (fixed, other)
  rw [fixedRead] at chart ⊢
  apply (nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC).injective
  rw [chart, MeasurableEquiv.apply_symm_apply]

/-- EACH original root and actual native free step chooses its copied
ALL-fixed tuple before the SAME OtherPhase volume. The unchanged recovered
original Q is then integrated against that tuple's genuine allFixedKernel. -/
theorem next_cut_native_remainder_physical_integral
    (root : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence) (freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)))
    (small : Definition73LinePhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true)))) (clock : ℝ) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (firstR data wf schedule last).incidence → ℝ≥0∞} (hQ : Measurable Q) :
    let free := terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther (clock, small)
    let fixed : Definition73FixedPhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false))) := fun edge =>
      generalCutFixedPhaseFromFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d root
        (definition73RestrictStarPhase d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) free.1)
        (generalCutOutputFixedEdge (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false edge)
    (∫⁻ other : NextOtherPhase data wf schedule last nextSchedule nextLast d,
      let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (root, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other))
      let step : ℝ × Definition73LinePhaseConfiguration d (firstR data wf schedule last).incidence :=
        (clock, lineExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small)
      ∫⁻ remainder, Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (free, remainder))
        ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
          (firstCutLive (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast
            (firstCutStandardFixed (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations
              root top step) step.2)) =
      ∫⁻ remainder, Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (free, remainder))
        ∂nextAllFixedKernel data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC presentations epsilon fixed := by
  dsimp only
  let free := terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther (clock, small)
  let fixed : Definition73FixedPhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false))) := fun edge =>
    generalCutFixedPhaseFromFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d root
      (definition73RestrictStarPhase d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) free.1)
      (generalCutOutputFixedEdge (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false edge)
  let test := fun remainder : Definition73AllEdgeRealAssociatedVariables d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false))) =>
    Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (free, remainder))
  have htest : Measurable test := hQ.comp
    ((measurable_recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d).comp
      (measurable_const.prodMk measurable_id))
  change (∫⁻ other : NextOtherPhase data wf schedule last nextSchedule nextLast d,
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (root, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other))
    let step : ℝ × Definition73LinePhaseConfiguration d (firstR data wf schedule last).incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small)
    ∫⁻ remainder, test remainder ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
      (firstCutLive (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast
        (firstCutStandardFixed (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations
          root top step) step.2)) =
    ∫⁻ remainder, test remainder
      ∂nextAllFixedKernel data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC presentations epsilon fixed
  rw [next_all_fixed_source_lintegral data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC
    presentations epsilon fixed htest]
  apply lintegral_congr
  intro other
  have input := next_cut_native_remainder_input data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC
    presentations root freeOther other small clock
  dsimp only at input ⊢
  rw [input]

end
end Boltzmann.Molecule.Section14NextCutNativeRemainderIntegral
