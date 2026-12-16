module

public import Boltzmann.Molecule.Definition814TerminalCutBackwardFactorization
public import Boltzmann.Molecule.Definition73ReverseLiveSpectatorReconstruction
public import Boltzmann.Molecule.Definition814TerminalFixedTopGlue
public import Boltzmann.Molecule.Definition814TerminalFreeNativeStep

/-!
# The actual terminal-cut backward law at every native top input

Hold the original fixed-top tuple and BOTH actual native complementary
tuples pointwise. The original backward raw law, read through the two
actual cut outputs, factors into the free output's OWN reverse-step law
and the fixed output's OWN complete backward raw law. The latter reads
its new fixed tops from the SAME decoded free raw state.

The full original reverse step is recovered by restoring its omitted
spectators from the same supplied original top. The exact native charts
then remove the fixed-complement tuple from the free input and decoder;
that tuple remains literally the fixed output's complementary input.
All empty lines, ordered phases and signed clocks remain in the test.

This theorem performs no Tonelli interchange or native-volume integration.
It assumes actual terminality, all-C, and original fixed ends being top,
but no source equation, support, positivity, fullness or normalization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalCutNativeTopFiber

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutOutputKernelComposition
open TerminalCutSchedule TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalOutputTopVolume TerminalFreeFixedBoundary TerminalFreeTopSplit
open TerminalFreeBackwardKernel TerminalFreeNativeStep TerminalFixedTopGlue
open TerminalCutBackwardFactorization ReverseLiveSpectatorReconstruction
open LiveLineRestriction BackwardSpectatorReconstruction
open BackwardPrefixSuccessor BackwardPrefixJoint RegularJointBackwardAssembly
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
  have htest : Measurable (fun pair : A × X => Q (free pair.1, pair.2)) :=
    hQ.comp ((hfree.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.lintegral_kernel_prod_right' (κ := pulled) htest

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection false)
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "fixedSchedule" => terminalOutputSchedule data wellFormed schedule last false
local notation "freePresentations" => terminalFreePresentations data wellFormed schedule last presentations
local notation "fixedPresentations" => terminalFixedPresentations data wellFormed schedule last presentations
local notation "freeIndex" =>
  Fin.cast (Eq.symm (terminalFree_atomCount data wellFormed schedule last)) (0 : Fin 1)
local notation "eFree" => terminalFreeLineEmbedding data wellFormed schedule last hlast
local notation "eFixed" => terminalFixedLineEmbedding data wellFormed schedule last hlast allC
local notation "split" => terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d
local notation "SF" => Definition73AllEdgeRealAssociatedVariables d (Free)
local notation "SR" => Definition73AllEdgeRealAssociatedVariables d (Fixed)
local notation "J" => generalCutJointOutputState (d := d) data wellFormed selection
local notation "R" => generalCutOriginalState (d := d)
  wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
local notation "decoder" =>
  terminalFreeNativeStepState (d := d) data wellFormed schedule last hlast presentations
local notation "boundary" =>
  outputFixedTopFromFreeState (d := d) data wellFormed selection false fixedAreTop

include hlast allC fixedAreTop

/-- SAME arbitrary full joint test at EVERY pair of actual native top
inputs. Both kernels on the right are the outputs' independently defined
own laws, with the fixed parameter supplied by this exact free raw state. -/
theorem lintegral_terminalCutBackward_nativeTop
    (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath)
    (fixedOther : ComplementTopPhase d fixedPath)
    {Q : SF × SR → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ outputs : SF × SR, Q outputs
      ∂(backwardRegularStateKernel (M := data.incidence) (d := d)
        schedule wellFormed.linePathWellFormed presentations epsilon
        ((topSplit (d := d) wellFormed.linePathWellFormed).symm
          (fixed, (split).symm (freeOther, fixedOther)))).map (J ∘ R)) =
      ∫⁻ step : ℝ × Definition73LinePhaseConfiguration d (Free), ∫⁻ remainder : SR,
        Q (decoder fixed freeOther step, remainder)
        ∂backwardRegularStateKernel (M := Fixed) (d := d)
          fixedSchedule fixedPath fixedPresentations epsilon
          ((topSplit (d := d) fixedPath).symm
            (boundary fixed (decoder fixed freeOther step), fixedOther))
        ∂actualReverseLiveKernel (M := Free) (d := d)
          freeSchedule freePath freePresentations freeIndex epsilon
          ((topSplit (d := d) freePath).symm
            (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast fixed, freeOther)) := by
  let top : Definition73LinePhaseConfiguration d data.incidence :=
    (topSplit (d := d) wellFormed.linePathWellFormed).symm
      (fixed, (split).symm (freeOther, fixedOther))
  let fixedKernel : Kernel (Definition73LinePhaseConfiguration d (Fixed)) SR :=
    backwardRegularStateKernel (M := Fixed) (d := d)
      fixedSchedule fixedPath fixedPresentations epsilon
  letI : IsSFiniteKernel fixedKernel :=
    isSFiniteKernel_backwardRegularStateKernel (M := Fixed) (d := d)
      fixedSchedule fixedPath fixedPresentations epsilon
  let stepTest : ℝ × Definition73LinePhaseConfiguration d data.incidence → ℝ≥0∞ :=
    fun step => ∫⁻ remainder,
      Q (terminalFreeStepState data wellFormed schedule last hlast presentations top step, remainder)
      ∂fixedKernel (lineRestrict (M := data.incidence) (N := Fixed) (d := d) eFixed step.2)
  have hfree : Measurable
      (terminalFreeStepState (d := d) data wellFormed schedule last hlast presentations top) :=
    Measurable.of_uncurry_left
      (f := terminalFreeStepState (d := d) data wellFormed schedule last hlast presentations)
      (x := top)
      (measurable_terminalFreeStepState (d := d)
        data wellFormed schedule last hlast presentations)
  have hinput : Measurable (fun step : ℝ × Definition73LinePhaseConfiguration d data.incidence =>
      lineRestrict (M := data.incidence) (N := Fixed) (d := d) eFixed step.2) :=
    (measurable_lineRestrict (M := data.incidence) (N := Fixed) (d := d) eFixed).comp measurable_snd
  have hstepTest : Measurable stepTest :=
    measurable_lintegral_pair_comap
      (A := ℝ × Definition73LinePhaseConfiguration d data.incidence)
      (B := SF) (C := Definition73LinePhaseConfiguration d (Fixed)) (X := SR)
      (Q := Q) fixedKernel
      (terminalFreeStepState (d := d) data wellFormed schedule last hlast presentations top)
      hfree
      (fun step : ℝ × Definition73LinePhaseConfiguration d data.incidence =>
        lineRestrict (M := data.incidence) (N := Fixed) (d := d) eFixed step.2)
      hinput hQ
  calc
    _ = ∫⁻ step, stepTest step
        ∂actualReverseLiveKernel schedule wellFormed.linePathWellFormed presentations last
          epsilon top := by
      refine (lintegral_terminalCutBackwardFactorization data wellFormed schedule last hlast allC
        presentations epsilon top hQ).trans ?_
      apply lintegral_congr
      intro step
      change (∫⁻ history,
        Q (terminalFreeStepState data wellFormed schedule last hlast presentations top step,
          terminalStateMeasurableEquiv fixedSchedule fixedPath fixedPresentations history)
        ∂backwardPrefixKernel fixedSchedule fixedPath fixedPresentations epsilon
          (Fixed).atomCount le_rfl (lineRestrict eFixed step.2)) =
        ∫⁻ remainder,
          Q (terminalFreeStepState data wellFormed schedule last hlast presentations top step,
            remainder)
          ∂backwardRegularStateKernel fixedSchedule fixedPath fixedPresentations epsilon
            (lineRestrict eFixed step.2)
      have htest : Measurable (fun remainder : SR =>
          Q (terminalFreeStepState data wellFormed schedule last hlast presentations top step,
            remainder)) :=
        hQ.comp (measurable_prodMk_left (x :=
          terminalFreeStepState data wellFormed schedule last hlast presentations top step))
      rw [backwardRegularStateKernel_apply]
      exact (lintegral_map htest
        (terminalStateMeasurableEquiv fixedSchedule fixedPath fixedPresentations).measurable).symm
    _ = ∫⁻ step, stepTest (stepExtend eFree top step)
        ∂actualReverseLiveKernel freeSchedule freePath freePresentations freeIndex epsilon
          (lineRestrict eFree top) := by
      rw [terminalFree_actualReverseLiveKernel_eq_map_extend
        data wellFormed schedule last hlast presentations epsilon top]
      exact lintegral_map hstepTest
        ((measurable_stepExtend (M := data.incidence) (N := Free) (d := d) eFree).comp
          (measurable_prodMk_left (x := top)))
    _ = _ := by
      have restricted := terminalFree_restrict_nativeOutputInput
        data wellFormed schedule last hlast allC fixed freeOther fixedOther
      change lineRestrict eFree top = _ at restricted
      rw [restricted]
      apply lintegral_congr
      intro step
      have decoded := terminalFreeNativeStepState_eq_extendedStep
        data wellFormed schedule last hlast presentations allC
        fixed freeOther fixedOther step.2 step.1
      change decoder fixed freeOther step =
        terminalFreeStepState data wellFormed schedule last hlast presentations top
          (step.1, lineExtend eFree top step.2) at decoded
      have chart := terminalFixed_topSplit_nativeExtendedFreeStep
        data wellFormed schedule last hlast allC fixedAreTop presentations
        fixed freeOther fixedOther step.2 step.1
      change topSplit fixedPath (lineRestrict eFixed (lineExtend eFree top step.2)) =
        (boundary fixed
          (terminalFreeStepState data wellFormed schedule last hlast presentations top
            (step.1, lineExtend eFree top step.2)), fixedOther) at chart
      have fixedInput : lineRestrict eFixed (lineExtend eFree top step.2) =
          (topSplit (d := d) fixedPath).symm
            (boundary fixed (decoder fixed freeOther step), fixedOther) := by
        apply (topSplit (d := d) fixedPath).injective
        rw [MeasurableEquiv.apply_symm_apply]
        exact chart.trans (congrArg (fun state : SF =>
          (boundary fixed state, fixedOther)) decoded.symm)
      change (∫⁻ remainder,
        Q (terminalFreeStepState data wellFormed schedule last hlast presentations top
          (step.1, lineExtend eFree top step.2), remainder)
        ∂fixedKernel (lineRestrict eFixed (lineExtend eFree top step.2))) = _
      exact (congrArg (fun free : SF => ∫⁻ remainder, Q (free, remainder)
          ∂fixedKernel (lineRestrict eFixed (lineExtend eFree top step.2))) decoded.symm).trans
        (congrArg (fun input : Definition73LinePhaseConfiguration d (Fixed) =>
          ∫⁻ remainder, Q (decoder fixed freeOther step, remainder) ∂fixedKernel input) fixedInput)

end

end Boltzmann.Molecule.TerminalCutNativeTopFiber
