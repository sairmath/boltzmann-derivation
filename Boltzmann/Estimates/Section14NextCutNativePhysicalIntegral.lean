module

public import Boltzmann.Estimates.Section14NextCutNativeTopPhysicalSource
public import Boltzmann.Estimates.Section14NextCutNativeRemainderIntegral

/-!
# Full actual next native physical integral with SAME Q

The actual first-R ALL-fixed phase fiber uses its OWN original Other
volume. Its literal scalar-one chart, actual next FREE native reverse
step and independently constructed OWN next remainder source transport
the SAME complete measurable Q. The copied tuple is chosen by the SAME
free state before the remainder kernel. This is the full source consumer
required by physical14.28/P6.1/Theorem1; canonical old-source kernel
specialization is the next direct integration consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutNativePhysicalIntegral

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalCutSchedule
open TerminalFreeLineEmbedding TerminalFreeFixedBoundary TerminalFreeBackwardKernel TerminalFixedLineEmbedding
open TerminalFreeNativeStep BackwardSpectatorReconstruction
open Section14FirstCutInitialPins Section14FirstCutCollisionLive
open Section14FirstCutComplementLines Section14FirstCutComplementVolume Section14FirstCutAllFixedSource
open Section14NextCutAllFixedSource Section14NextCutOtherVolume Section14NextCutFreeNativeInput
open Section14NextCutNativeTopPhysicalSource Section14NextCutNativeRemainderIntegral
open GeneralCutRawStateRecovery BackwardPrefixSuccessor RegularJointBackwardAssembly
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

variable
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (nextTerminal : nextLast.val + 1 = (firstR data wf schedule last).incidence.atomCount)
  (selectedC : (firstR data wf schedule last).incidence.atomKind (nextSchedule.atomAt nextLast) = .C)
  (presentations : (firstR data wf schedule last).incidence.Definition73AtomBranchPresentationFamily)
  {d : ℕ}

private def copied (root : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence) (free : (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true)))) :
    Definition73FixedPhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false))) := fun edge =>
  generalCutFixedPhaseFromFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d root
    (definition73RestrictStarPhase d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) free.1)
    (generalCutOutputFixedEdge (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false edge)

private theorem measurable_copied (root : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence) :
    Measurable (copied (d := d) data wf schedule last nextSchedule nextLast root) := by
  apply measurable_pi_lambda
  intro edge
  exact (measurable_pi_apply (generalCutOutputFixedEdge (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false edge)).comp
    ((measurable_generalCutFixedPhaseFromFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d
      root).comp
        ((measurable_definition73RestrictStarPhase d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true)))).comp measurable_fst))

private instance phase_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance other_sigmaFinite :
    SigmaFinite (volume : Measure (NextOtherPhase data wf schedule last nextSchedule nextLast d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private theorem kernel_sfinite (epsilon : ℝ) :
    IsSFiniteKernel (nextAllFixedKernel (d := d) data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC presentations epsilon) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
  unfold nextAllFixedKernel
  infer_instance

private theorem native_free_lintegral
    (epsilon : ℝ) (root : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence)
    (freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))) {T : (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) → ℝ≥0∞} (hT : Measurable T) :
    (∫⁻ small, T (terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther small)
      ∂actualReverseLiveKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon
        ((topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).symm (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root), freeOther))) =
      ∫⁻ free, T free ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
        ((topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).symm (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root), freeOther)) := by
  let top := (topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).symm (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root), freeOther)
  let one := terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast
  have law := singletonBackwardRegularState_map_explicit (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) one epsilon top
  have nativeLaw : (actualReverseLiveKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon top).map
      (terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther) =
        backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon top := by
    change (actualReverseLiveKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon top).map
      (fun step => terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther step) = _
    dsimp only [terminalFreeNativeStepState, Fin.cast]
    exact law
  rw [← nativeLaw]
  exact (lintegral_map hT
    (measurable_terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther)).symm

private theorem native_top_chart_integral
    {epsilon : ℝ} (he : 0 < epsilon) (root : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence)
    (freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))) (other : NextOtherPhase data wf schedule last nextSchedule nextLast d)
    {Q : Definition73AllEdgeRealAssociatedVariables d (firstR data wf schedule last).incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂backwardRegularStateKernel nextSchedule (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) presentations epsilon
      ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (root, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other)))) =
      ∫⁻ small, ∫⁻ remainder,
        Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d
          (terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther small, remainder))
        ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
          ((nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC).symm
            (copied data wf schedule last nextSchedule nextLast root
              (terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther small), other))
        ∂actualReverseLiveKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon
          ((topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).symm (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root), freeOther)) := by
  have native := next_cut_native_top_physical_source data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal
    presentations selectedC he root freeOther other hQ
  refine native.trans ?_
  apply lintegral_congr
  intro small
  have input := next_cut_native_remainder_input data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC
    presentations root freeOther other small.2 small.1
  dsimp only at input ⊢
  rw [input]
  rfl

private theorem native_other_integral
    {epsilon : ℝ} (he : 0 < epsilon) (root : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence)
    (freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)))
    {Q : Definition73AllEdgeRealAssociatedVariables d (firstR data wf schedule last).incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ other : NextOtherPhase data wf schedule last nextSchedule nextLast d,
      ∫⁻ state, Q state ∂backwardRegularStateKernel nextSchedule (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) presentations epsilon
        ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (root, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other)))) =
      ∫⁻ small, ∫⁻ remainder,
        Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d
          (terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther small, remainder))
        ∂nextAllFixedKernel data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC presentations epsilon
          (copied data wf schedule last nextSchedule nextLast root
            (terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther small))
        ∂actualReverseLiveKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon
          ((topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).symm (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root), freeOther)) := by
  let phi := copied (d := d) data wf schedule last nextSchedule nextLast root
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d) (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon
  have hphysical : Measurable (fun pair : (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) × (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false))) =>
      Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d pair)) :=
    hQ.comp (measurable_recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d)
  have hphi : Measurable phi := measurable_copied data wf schedule last nextSchedule nextLast root
  let decoder := terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther
  let freeLaw := actualReverseLiveKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon
    ((topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).symm (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root), freeOther))
  let f := fun (other : NextOtherPhase data wf schedule last nextSchedule nextLast d)
      (small : ℝ × Definition73LinePhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true)))) =>
    ∫⁻ remainder, Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (decoder small, remainder))
      ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
        ((nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC).symm (phi (decoder small), other))
  have hdecoder : Measurable decoder :=
    measurable_terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther
  have hf : Measurable (Function.uncurry f) := measurable_lintegral_pair_comap
    (A := NextOtherPhase data wf schedule last nextSchedule nextLast d × (ℝ × Definition73LinePhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true)))))
    (B := (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true)))) (C := Definition73LinePhaseConfiguration d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false)))) (X := (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false))))
    (backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon)
    (fun pair => decoder pair.2) (hdecoder.comp measurable_snd)
    (fun pair => (nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC).symm
      (phi (decoder pair.2), pair.1))
    ((nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC).symm.measurable.comp
      ((hphi.comp (hdecoder.comp measurable_snd)).prodMk measurable_fst)) hphysical
  calc
    _ = ∫⁻ other : NextOtherPhase data wf schedule last nextSchedule nextLast d, ∫⁻ small, f other small ∂freeLaw := by
      apply lintegral_congr
      intro other
      exact native_top_chart_integral data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC presentations
        he root freeOther other hQ
    _ = ∫⁻ small, (∫⁻ other : NextOtherPhase data wf schedule last nextSchedule nextLast d, f other small) ∂freeLaw :=
      lintegral_lintegral_swap hf.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro small
      have htest : Measurable (fun remainder : (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false))) =>
          Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (decoder small, remainder))) :=
        hphysical.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ other : NextOtherPhase data wf schedule last nextSchedule nextLast d, ∫⁻ remainder,
        Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (decoder small, remainder))
          ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) (terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
            ((nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC).symm (phi (decoder small), other))) =
        ∫⁻ remainder, Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (decoder small, remainder))
          ∂nextAllFixedKernel data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC presentations epsilon (phi (decoder small))
      exact (next_all_fixed_source_lintegral data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC
        presentations epsilon (phi (decoder small)) htest).symm

/-- EACH original root retains the SAME arbitrary full physical Q through
the genuine actual free retained-top source and its independently defined
ALL-fixed remainder kernel. The SAME free state chooses the tuple first. -/
theorem next_cut_native_physical_integral
    {epsilon : ℝ} (he : 0 < epsilon) (root : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d (firstR data wf schedule last).incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ oldOther : Section14FirstCutComplementVolume.OtherPhase data wf schedule last d,
      ∫⁻ state, Q state ∂backwardRegularStateKernel nextSchedule (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) presentations epsilon
        ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (root, oldOther))) =
      ∫⁻ free, ∫⁻ remainder,
        Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (free, remainder))
        ∂nextAllFixedKernel data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC presentations epsilon
          (fun edge => generalCutFixedPhaseFromFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d
            root
            (definition73RestrictStarPhase d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) free.1)
            (generalCutOutputFixedEdge (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false edge))
        ∂retainedFixedTopKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
          (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root)) := by
  let K := nextAllFixedKernel (d := d) data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC presentations epsilon
  let phi := copied (d := d) data wf schedule last nextSchedule nextLast root
  let T := fun free : (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) => ∫⁻ remainder,
    Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (free, remainder)) ∂K (phi free)
  letI : IsSFiniteKernel K := kernel_sfinite data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC presentations epsilon
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) nextSchedule (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) presentations epsilon
  have hphysical : Measurable (fun pair : (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) × (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false))) =>
      Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d pair)) :=
    hQ.comp (measurable_recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d)
  have hphi : Measurable phi := measurable_copied data wf schedule last nextSchedule nextLast root
  have hT : Measurable T := measurable_lintegral_pair_comap K id measurable_id phi hphi hphysical
  let originalTest := fun other : Section14FirstCutComplementVolume.OtherPhase data wf schedule last d => ∫⁻ state, Q state
    ∂backwardRegularStateKernel nextSchedule (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) presentations epsilon ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (root, other))
  have horiginal : Measurable originalTest :=
    hQ.lintegral_kernel.comp ((allFixedSplit data wf schedule last hlast fixedAreTop).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  calc
    _ = ∫⁻ freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)),
        ∫⁻ other : NextOtherPhase data wf schedule last nextSchedule nextLast d,
          originalTest ((nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, other)) := by
      exact original_other_volume_eq_next_cut data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC horiginal
    _ = ∫⁻ freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)),
        ∫⁻ small, T (terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther small)
          ∂actualReverseLiveKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon
            ((topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).symm (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root), freeOther)) := by
      apply lintegral_congr
      intro freeOther
      exact native_other_integral data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC presentations
        he root freeOther hQ
    _ = _ := by
      change (∫⁻ freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)),
        ∫⁻ small, T (terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations (sourceFixedTopInput data wf schedule last root) freeOther small)
          ∂actualReverseLiveKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) (Fin.cast (Eq.symm (terminalFree_atomCount (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast)) (0 : Fin 1)) epsilon
            ((topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).symm (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root), freeOther))) =
        ∫⁻ free, T free ∂retainedFixedTopKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
          (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root))
      rw [lintegral_retainedFixedTopKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) epsilon
        (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal (sourceFixedTopInput data wf schedule last root)) hT]
      apply lintegral_congr
      intro freeOther
      exact native_free_lintegral data wf schedule last nextSchedule nextLast nextTerminal presentations epsilon root freeOther hT

end
end Boltzmann.Molecule.Section14NextCutNativePhysicalIntegral
