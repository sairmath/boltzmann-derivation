module

public import Boltzmann.Estimates.Section14FirstCutNativeTopPhysicalSource
public import Boltzmann.Estimates.Section14FirstCutNativeRemainderIntegral

/-!
# SAME full physical Q in the actual native first-cut integral

For EACH original fixed root, the independently defined original
retained-top source equals the actual free retained-top source followed
by the concrete ALL-fixed remainder source. The SAME actual free state
chooses every copied phase before the remainder integral. Only the
proved original complement chart and genuine free step law are used.
This is the native source consumed by physical14.28/P6.1/Theorem1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutNativePhysicalIntegral

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalCutSchedule
open TerminalFreeLineEmbedding TerminalFreeFixedBoundary TerminalFreeBackwardKernel
open TerminalFixedLineEmbedding
open TerminalFreeNativeStep BackwardSpectatorReconstruction
open Section14FirstCutInitialPins Section14FirstCutCollisionLive
open Section14FirstCutComplementVolume Section14FirstCutAllFixedSource
open Section14FirstCutNativeTopPhysicalSource Section14FirstCutNativeRemainderIntegral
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

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  {d : ℕ}

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection true)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "freeSchedule" => terminalOutputSchedule data wf schedule last true
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "freeP" => terminalFreePresentations data wf schedule last presentations
local notation "fixedP" => terminalFixedPresentations data wf schedule last presentations
local notation "freeIndex" => Fin.cast (Eq.symm (terminalFree_atomCount data wf schedule last)) (0 : Fin 1)
local notation "embedding" => terminalFreeLineEmbedding data wf schedule last hlast
local notation "split" => firstCutComplementSplit data wf schedule last hlast fixedAreTop d
local notation "SF" => Definition73AllEdgeRealAssociatedVariables d (Free)
local notation "SR" => Definition73AllEdgeRealAssociatedVariables d (Fixed)

private def copied (root : FixedTopPhase d data.incidence) (free : SF) :
    Definition73FixedPhaseConfiguration d (Fixed) := fun edge =>
  generalCutFixedPhaseFromFree data wf selection d (fixedTopToAllFixed data fixedAreTop root)
    (definition73RestrictStarPhase d (Free) free.1)
    (generalCutOutputFixedEdge data wf selection false edge)

private theorem measurable_copied (root : FixedTopPhase d data.incidence) :
    Measurable (copied (d := d) data wf schedule last fixedAreTop root) := by
  apply measurable_pi_lambda
  intro edge
  exact (measurable_pi_apply (generalCutOutputFixedEdge data wf selection false edge)).comp
    ((measurable_generalCutFixedPhaseFromFree data wf selection d
      (fixedTopToAllFixed data fixedAreTop root)).comp
        ((measurable_definition73RestrictStarPhase d (Free)).comp measurable_fst))

private instance phase_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance other_sigmaFinite :
    SigmaFinite (volume : Measure (OtherPhase data wf schedule last d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private theorem kernel_sfinite (epsilon : ℝ) :
    IsSFiniteKernel (allFixedKernel (d := d) data wf schedule last hlast fixedAreTop presentations epsilon) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) fixedSchedule fixedPath fixedP epsilon
  unfold allFixedKernel
  infer_instance

private theorem native_free_lintegral
    (epsilon : ℝ) (root : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath) {T : SF → ℝ≥0∞} (hT : Measurable T) :
    (∫⁻ small, T (terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther small)
      ∂actualReverseLiveKernel freeSchedule freePath freeP freeIndex epsilon
        ((topSplit freePath).symm (terminalFreeFixedTop data wf schedule last hlast root, freeOther))) =
      ∫⁻ free, T free ∂backwardRegularStateKernel freeSchedule freePath freeP epsilon
        ((topSplit freePath).symm (terminalFreeFixedTop data wf schedule last hlast root, freeOther)) := by
  let top := (topSplit freePath).symm (terminalFreeFixedTop data wf schedule last hlast root, freeOther)
  let one := terminalFree_atomCount data wf schedule last
  have law := singletonBackwardRegularState_map_explicit freeSchedule freePath freeP one epsilon top
  have nativeLaw : (actualReverseLiveKernel freeSchedule freePath freeP freeIndex epsilon top).map
      (terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther) =
        backwardRegularStateKernel freeSchedule freePath freeP epsilon top := by
    change (actualReverseLiveKernel freeSchedule freePath freeP freeIndex epsilon top).map
      (fun step => terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther step) = _
    dsimp only [terminalFreeNativeStepState, Fin.cast]
    exact law
  rw [← nativeLaw]
  exact (lintegral_map hT
    (measurable_terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther)).symm

private theorem native_top_chart_integral
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    {epsilon : ℝ} (he : 0 < epsilon) (root : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath) (other : OtherPhase data wf schedule last d)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂backwardRegularStateKernel schedule hp presentations epsilon
      ((topSplit hp).symm (root, (split).symm (freeOther, other)))) =
      ∫⁻ small, ∫⁻ remainder,
        Q (recoverOriginalCutPair data wf selection d
          (terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther small, remainder))
        ∂backwardRegularStateKernel fixedSchedule fixedPath fixedP epsilon
          ((allFixedSplit data wf schedule last hlast fixedAreTop).symm
            (copied data wf schedule last fixedAreTop root
              (terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther small), other))
        ∂actualReverseLiveKernel freeSchedule freePath freeP freeIndex epsilon
          ((topSplit freePath).symm (terminalFreeFixedTop data wf schedule last hlast root, freeOther)) := by
  have native := first_cut_native_top_physical_source data wf schedule last hlast fixedAreTop
    presentations selectedC he root freeOther other hQ
  refine native.trans ?_
  apply lintegral_congr
  intro small
  have input := first_cut_native_remainder_input data wf schedule last hlast fixedAreTop
    presentations root freeOther other small.2 small.1
  dsimp only at input ⊢
  rw [input]
  rfl

private theorem native_other_integral
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    {epsilon : ℝ} (he : 0 < epsilon) (root : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ other : OtherPhase data wf schedule last d,
      ∫⁻ state, Q state ∂backwardRegularStateKernel schedule hp presentations epsilon
        ((topSplit hp).symm (root, (split).symm (freeOther, other)))) =
      ∫⁻ small, ∫⁻ remainder,
        Q (recoverOriginalCutPair data wf selection d
          (terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther small, remainder))
        ∂allFixedKernel data wf schedule last hlast fixedAreTop presentations epsilon
          (copied data wf schedule last fixedAreTop root
            (terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther small))
        ∂actualReverseLiveKernel freeSchedule freePath freeP freeIndex epsilon
          ((topSplit freePath).symm (terminalFreeFixedTop data wf schedule last hlast root, freeOther)) := by
  let phi := copied (d := d) data wf schedule last fixedAreTop root
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) fixedSchedule fixedPath fixedP epsilon
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d) freeSchedule freePath freeP freeIndex epsilon
  have hphysical : Measurable (fun pair : SF × SR =>
      Q (recoverOriginalCutPair data wf selection d pair)) :=
    hQ.comp (measurable_recoverOriginalCutPair data wf selection d)
  have hphi : Measurable phi := measurable_copied data wf schedule last fixedAreTop root
  let decoder := terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther
  let freeLaw := actualReverseLiveKernel freeSchedule freePath freeP freeIndex epsilon
    ((topSplit freePath).symm (terminalFreeFixedTop data wf schedule last hlast root, freeOther))
  let f := fun (other : OtherPhase data wf schedule last d)
      (small : ℝ × Definition73LinePhaseConfiguration d (Free)) =>
    ∫⁻ remainder, Q (recoverOriginalCutPair data wf selection d (decoder small, remainder))
      ∂backwardRegularStateKernel fixedSchedule fixedPath fixedP epsilon
        ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (phi (decoder small), other))
  have hdecoder : Measurable decoder :=
    measurable_terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther
  have hf : Measurable (Function.uncurry f) := measurable_lintegral_pair_comap
    (A := OtherPhase data wf schedule last d × (ℝ × Definition73LinePhaseConfiguration d (Free)))
    (B := SF) (C := Definition73LinePhaseConfiguration d (Fixed)) (X := SR)
    (backwardRegularStateKernel fixedSchedule fixedPath fixedP epsilon)
    (fun pair => decoder pair.2) (hdecoder.comp measurable_snd)
    (fun pair => (allFixedSplit data wf schedule last hlast fixedAreTop).symm
      (phi (decoder pair.2), pair.1))
    ((allFixedSplit data wf schedule last hlast fixedAreTop).symm.measurable.comp
      ((hphi.comp (hdecoder.comp measurable_snd)).prodMk measurable_fst)) hphysical
  calc
    _ = ∫⁻ other : OtherPhase data wf schedule last d, ∫⁻ small, f other small ∂freeLaw := by
      apply lintegral_congr
      intro other
      exact native_top_chart_integral data wf schedule last hlast fixedAreTop presentations
        selectedC he root freeOther other hQ
    _ = ∫⁻ small, (∫⁻ other : OtherPhase data wf schedule last d, f other small) ∂freeLaw :=
      lintegral_lintegral_swap hf.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro small
      have htest : Measurable (fun remainder : SR =>
          Q (recoverOriginalCutPair data wf selection d (decoder small, remainder))) :=
        hphysical.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ other : OtherPhase data wf schedule last d, ∫⁻ remainder,
        Q (recoverOriginalCutPair data wf selection d (decoder small, remainder))
          ∂backwardRegularStateKernel fixedSchedule fixedPath fixedP epsilon
            ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (phi (decoder small), other))) =
        ∫⁻ remainder, Q (recoverOriginalCutPair data wf selection d (decoder small, remainder))
          ∂allFixedKernel data wf schedule last hlast fixedAreTop presentations epsilon (phi (decoder small))
      exact (all_fixed_remainder_source_lintegral data wf schedule last hlast fixedAreTop
        presentations epsilon (phi (decoder small)) htest).symm

/-- EACH original root retains the SAME arbitrary full physical Q through
the genuine actual free retained-top source and its independently defined
ALL-fixed remainder kernel. The SAME free state chooses the tuple first. -/
theorem first_cut_native_physical_integral
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    {epsilon : ℝ} (he : 0 < epsilon) (root : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule hp presentations epsilon root) =
      ∫⁻ free, ∫⁻ remainder,
        Q (recoverOriginalCutPair data wf selection d (free, remainder))
        ∂allFixedKernel data wf schedule last hlast fixedAreTop presentations epsilon
          (fun edge => generalCutFixedPhaseFromFree data wf selection d
            (fixedTopToAllFixed data fixedAreTop root)
            (definition73RestrictStarPhase d (Free) free.1)
            (generalCutOutputFixedEdge data wf selection false edge))
        ∂retainedFixedTopKernel freeSchedule freePath freeP epsilon
          (terminalFreeFixedTop data wf schedule last hlast root) := by
  let K := allFixedKernel (d := d) data wf schedule last hlast fixedAreTop presentations epsilon
  let phi := copied (d := d) data wf schedule last fixedAreTop root
  let T := fun free : SF => ∫⁻ remainder,
    Q (recoverOriginalCutPair data wf selection d (free, remainder)) ∂K (phi free)
  letI : IsSFiniteKernel K := kernel_sfinite data wf schedule last hlast fixedAreTop presentations epsilon
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) schedule hp presentations epsilon
  have hphysical : Measurable (fun pair : SF × SR =>
      Q (recoverOriginalCutPair data wf selection d pair)) :=
    hQ.comp (measurable_recoverOriginalCutPair data wf selection d)
  have hphi : Measurable phi := measurable_copied data wf schedule last fixedAreTop root
  have hT : Measurable T := measurable_lintegral_pair_comap K id measurable_id phi hphi hphysical
  let originalTest := fun other : ComplementTopPhase d hp => ∫⁻ state, Q state
    ∂backwardRegularStateKernel schedule hp presentations epsilon ((topSplit hp).symm (root, other))
  have horiginal : Measurable originalTest :=
    hQ.lintegral_kernel.comp ((topSplit hp).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  calc
    _ = ∫⁻ freeOther : ComplementTopPhase d freePath,
        ∫⁻ other : OtherPhase data wf schedule last d,
          originalTest ((split).symm (freeOther, other)) := by
      rw [lintegral_retainedFixedTopKernel schedule hp presentations epsilon root hQ]
      exact original_complement_volume_eq_first_cut data wf schedule last hlast fixedAreTop horiginal
    _ = ∫⁻ freeOther : ComplementTopPhase d freePath,
        ∫⁻ small, T (terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther small)
          ∂actualReverseLiveKernel freeSchedule freePath freeP freeIndex epsilon
            ((topSplit freePath).symm (terminalFreeFixedTop data wf schedule last hlast root, freeOther)) := by
      apply lintegral_congr
      intro freeOther
      exact native_other_integral data wf schedule last hlast fixedAreTop presentations
        selectedC he root freeOther hQ
    _ = _ := by
      change (∫⁻ freeOther : ComplementTopPhase d freePath,
        ∫⁻ small, T (terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther small)
          ∂actualReverseLiveKernel freeSchedule freePath freeP freeIndex epsilon
            ((topSplit freePath).symm (terminalFreeFixedTop data wf schedule last hlast root, freeOther))) =
        ∫⁻ free, T free ∂retainedFixedTopKernel freeSchedule freePath freeP epsilon
          (terminalFreeFixedTop data wf schedule last hlast root)
      rw [lintegral_retainedFixedTopKernel freeSchedule freePath freeP epsilon
        (terminalFreeFixedTop data wf schedule last hlast root) hT]
      apply lintegral_congr
      intro freeOther
      exact native_free_lintegral data wf schedule last hlast presentations epsilon root freeOther hT

end
end Boltzmann.Molecule.Section14FirstCutNativePhysicalIntegral
