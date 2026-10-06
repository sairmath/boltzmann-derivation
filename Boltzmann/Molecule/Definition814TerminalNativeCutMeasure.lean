module

public import Boltzmann.Molecule.Definition814TerminalCutNativeTopFiber
public import Boltzmann.Molecule.Definition814TerminalFreeNativeBackwardLaw
public import Boltzmann.Molecule.Definition814TerminalNativeCutKernel

/-!
# Native measure composition for a terminal singleton all-C cut

The original retained-fixed-top kernel, mapped to the two ACTUAL complete
raw cut outputs, equals the independently constructed free-outer / fixed-inner
composition of their OWN retained-fixed-top kernels. Every original fixed
tuple is retained, including the actual copied fixed input read from the SAME
free raw state. Original fixed ends are explicitly required to be top ends.

The original complementary volume is split on the exact output carriers.
The free reverse law and its full raw decoder are independent of the fixed
complementary tuple, permitting ONE genuine s-finite Tonelli interchange.
All tests are arbitrary joint extended-nonnegative tests. No mass division,
normalization, positivity, fullness or source-identity premise is introduced.
Empty complementary carriers, empty fixed histories and signed clocks remain.

This is the terminal singleton all-C backward regular-fiber result, not
general Proposition 8.14, unrestricted Delta, or the printed epsilon scaling.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalNativeCutMeasure

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutOutputKernelComposition
open TerminalCutSchedule TerminalCutTopCoordinates
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding TerminalFreeFixedBoundary
open RetainedFixedTopDisintegration RegularJointBackwardAssembly BackwardPrefixSuccessor
open TerminalOutputTopVolume TerminalFreeNativeStep TerminalFreeNativeBackwardLaw
open TerminalCutNativeTopFiber TerminalNativeCutKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Measurable parameter integration on the genuine comapped kernel.
Keeping the carriers abstract avoids unfolding actual cut geometry here. -/
private theorem measurable_parameter_lintegral
    {A B Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (kernel : Kernel B Y) [IsSFiniteKernel kernel]
    (input : A → B) (hinput : Measurable input)
    {test : A × Y → ℝ≥0∞} (htest : Measurable test) :
    Measurable (fun a => ∫⁻ y, test (a, y) ∂kernel (input a)) := by
  let shifted := kernel.comap input hinput
  letI : IsSFiniteKernel shifted := by
    dsimp only [shifted]
    infer_instance
  exact htest.lintegral_kernel_prod_right' (κ := shifted)

private instance phaseVolume_sigmaFinite (d : ℕ) :
    SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance complementTopVolume_sigmaFinite {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) :
    SigmaFinite (volume : Measure (ComplementTopPhase d hpath)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen false)
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "fixedSchedule" => terminalOutputSchedule data wellFormed schedule last false
local notation "freePresentations" => terminalFreePresentations data wellFormed schedule last
local notation "fixedPresentations" => terminalFixedPresentations data wellFormed schedule last
local notation "SF" => Definition73AllEdgeRealAssociatedVariables d (Free)
local notation "SR" => Definition73AllEdgeRealAssociatedVariables d (Fixed)
local notation "CF" => ComplementTopPhase d freePath
local notation "CR" => ComplementTopPhase d fixedPath
local notation "freeIndex" =>
  Fin.cast (Eq.symm (terminalFree_atomCount data wellFormed schedule last)) (0 : Fin 1)
local notation "J" => generalCutJointOutputState (d := d) data wellFormed chosen
local notation "R" => generalCutOriginalState (d := d)
  wellFormed.linePathWellFormed wellFormed.parentAcyclic chosen

variable (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

private theorem measurable_fixedInner
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    {Q : SF × SR → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun free : SF => ∫⁻ remainder, Q (free, remainder)
      ∂retainedFixedTopKernel fixedSchedule fixedPath (fixedPresentations presentations) epsilon
        (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed free)) := by
  letI := isSFiniteKernel_terminalFixedNativeKernel (d := d)
    data wellFormed schedule last fixedAreTop presentations epsilon
  exact hQ.lintegral_kernel_prod_right''
    (η := terminalFixedNativeKernel (d := d)
      data wellFormed schedule last fixedAreTop presentations epsilon) (a := fixed)

/-- The sole interchange is between a native fixed complementary volume
and an OWN free-step law which has no fixed-complement parameter. -/
private theorem lintegral_fixedComplement_freeStep
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence) (freeOther : CF)
    {Q : SF × SR → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ fixedOther : CR, ∫⁻ step,
      ∫⁻ remainder, Q
        (terminalFreeNativeStepState data wellFormed schedule last hlast presentations
          fixed freeOther step, remainder)
        ∂backwardRegularStateKernel fixedSchedule fixedPath (fixedPresentations presentations)
          epsilon ((topSplit fixedPath).symm
            (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed
              (terminalFreeNativeStepState data wellFormed schedule last hlast presentations
                fixed freeOther step), fixedOther))
        ∂actualReverseLiveKernel freeSchedule freePath (freePresentations presentations)
          freeIndex epsilon ((topSplit freePath).symm
            (terminalFreeFixedTop data wellFormed schedule last hlast fixed, freeOther))
        ∂(volume : Measure CR)) =
      ∫⁻ free, ∫⁻ remainder, Q (free, remainder)
        ∂retainedFixedTopKernel fixedSchedule fixedPath (fixedPresentations presentations)
          epsilon (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed free)
        ∂backwardRegularStateKernel freeSchedule freePath (freePresentations presentations)
          epsilon ((topSplit freePath).symm
            (terminalFreeFixedTop data wellFormed schedule last hlast fixed, freeOther)) := by
  let Step := ℝ × Definition73LinePhaseConfiguration d (Free)
  let decoder : Step → SF := terminalFreeNativeStepState data wellFormed schedule last hlast
    presentations fixed freeOther
  let boundary : SF → FixedTopPhase d (Fixed) :=
    outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed
  let ownStep := actualReverseLiveKernel freeSchedule freePath (freePresentations presentations)
    freeIndex epsilon ((topSplit freePath).symm
      (terminalFreeFixedTop data wellFormed schedule last hlast fixed, freeOther))
  let G : SF × CR → ℝ≥0∞ := fun pair => ∫⁻ remainder, Q (pair.1, remainder)
    ∂backwardRegularStateKernel fixedSchedule fixedPath (fixedPresentations presentations)
      epsilon ((topSplit fixedPath).symm (boundary pair.1, pair.2))
  let H : SF → ℝ≥0∞ := fun free => ∫⁻ remainder, Q (free, remainder)
    ∂retainedFixedTopKernel fixedSchedule fixedPath (fixedPresentations presentations)
      epsilon (boundary free)
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d) freeSchedule freePath
    (freePresentations presentations) freeIndex epsilon
  letI : SFinite ownStep := by
    dsimp only [ownStep]
    infer_instance
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) fixedSchedule fixedPath
    (fixedPresentations presentations) epsilon
  have hdecoder : Measurable decoder :=
    measurable_terminalFreeNativeStepState data wellFormed schedule last hlast presentations
      fixed freeOther
  have hboundary : Measurable boundary :=
    (measurable_terminalFixedNativeInput (d := d)
      data wellFormed schedule last fixedAreTop).comp
        (measurable_prodMk_left (x := fixed))
  have htop : Measurable (fun pair : SF × CR =>
      (topSplit fixedPath).symm (boundary pair.1, pair.2)) :=
    (topSplit fixedPath).symm.measurable.comp
      ((hboundary.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable G := measurable_parameter_lintegral
    (backwardRegularStateKernel fixedSchedule fixedPath (fixedPresentations presentations) epsilon)
    (fun pair : SF × CR => (topSplit fixedPath).symm (boundary pair.1, pair.2)) htop
    (hQ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hswap : Measurable (fun pair : CR × Step => G (decoder pair.2, pair.1)) :=
    hG.comp ((hdecoder.comp measurable_snd).prodMk measurable_fst)
  have hH : Measurable H := measurable_fixedInner data wellFormed schedule last
    fixedAreTop presentations epsilon fixed hQ
  change (∫⁻ fixedOther : CR, ∫⁻ step : Step, G (decoder step, fixedOther)
      ∂ownStep ∂(volume : Measure CR)) =
    ∫⁻ free, H free ∂backwardRegularStateKernel freeSchedule freePath
      (freePresentations presentations) epsilon ((topSplit freePath).symm
        (terminalFreeFixedTop data wellFormed schedule last hlast fixed, freeOther))
  calc
    _ = ∫⁻ step : Step, ∫⁻ fixedOther : CR, G (decoder step, fixedOther)
          ∂(volume : Measure CR) ∂ownStep :=
      lintegral_lintegral_swap hswap.aemeasurable
    _ = ∫⁻ step : Step, H (decoder step) ∂ownStep := by
      apply lintegral_congr
      intro step
      exact (lintegral_retainedFixedTopKernel fixedSchedule fixedPath
        (fixedPresentations presentations) epsilon (boundary (decoder step))
        (hQ.comp (measurable_const.prodMk measurable_id))).symm
    _ = _ := (lintegral_terminalFreeNativeBackwardLaw data wellFormed schedule last hlast
      presentations epsilon fixed freeOther hH).symm

/-- SAME arbitrary joint raw-state test at EVERY original supplied fixed
tuple, with exact native volumes and independent actual output kernels. -/
theorem lintegral_retainedFixedTop_terminalNativeCut
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    {Q : SF × SR → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ outputs, Q outputs
      ∂(retainedFixedTopKernel schedule wellFormed.linePathWellFormed
        presentations epsilon fixed).map (J ∘ R)) =
      ∫⁻ outputs, Q outputs ∂terminalNativeCutKernel data wellFormed schedule last hlast
        fixedAreTop presentations epsilon fixed := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d)
    schedule wellFormed.linePathWellFormed presentations epsilon
  have hreader : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed chosen).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic chosen d)
  have hinner : Measurable (fun other : ComplementTopPhase d wellFormed.linePathWellFormed =>
      ∫⁻ state, Q ((J ∘ R) state)
        ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed presentations epsilon
          ((topSplit wellFormed.linePathWellFormed).symm (fixed, other))) := by
    have hintegral : Measurable (fun top : Definition73LinePhaseConfiguration d data.incidence =>
        ∫⁻ state, Q ((J ∘ R) state)
          ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed
            presentations epsilon top) := (hQ.comp hreader).lintegral_kernel
    exact hintegral.comp
      ((topSplit wellFormed.linePathWellFormed).symm.measurable.comp
        (measurable_prodMk_left (x := fixed)))
  have hH := measurable_fixedInner data wellFormed schedule last fixedAreTop presentations
    epsilon fixed hQ
  have htest : Measurable (fun state => Q (J (R state))) := hQ.comp hreader
  refine (lintegral_map hQ hreader).trans ?_
  refine (lintegral_retainedFixedTopKernel schedule wellFormed.linePathWellFormed
    presentations epsilon fixed (F := fun state => Q (J (R state))) htest).trans ?_
  calc
    _ = ∫⁻ freeOther : CF, ∫⁻ fixedOther : CR,
        ∫⁻ state, Q ((J ∘ R) state)
          ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed presentations epsilon
            ((topSplit wellFormed.linePathWellFormed).symm
              (fixed, (terminalOutputComplementTopSplit data wellFormed schedule last hlast
                allC d).symm (freeOther, fixedOther)))
          ∂(volume : Measure CR) ∂(volume : Measure CF) :=
      lintegral_original_eq_terminalOutputComplementTopSplit
        data wellFormed schedule last hlast allC hinner
    _ = ∫⁻ freeOther : CF, ∫⁻ fixedOther : CR, ∫⁻ step,
        ∫⁻ remainder, Q
          (terminalFreeNativeStepState data wellFormed schedule last hlast presentations
            fixed freeOther step, remainder)
          ∂backwardRegularStateKernel fixedSchedule fixedPath (fixedPresentations presentations)
            epsilon ((topSplit fixedPath).symm
              (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed
                (terminalFreeNativeStepState data wellFormed schedule last hlast presentations
                  fixed freeOther step), fixedOther))
          ∂actualReverseLiveKernel freeSchedule freePath (freePresentations presentations)
            freeIndex epsilon ((topSplit freePath).symm
              (terminalFreeFixedTop data wellFormed schedule last hlast fixed, freeOther))
          ∂(volume : Measure CR) ∂(volume : Measure CF) := by
      apply lintegral_congr
      intro freeOther
      apply lintegral_congr
      intro fixedOther
      have fiber := lintegral_terminalCutBackward_nativeTop data wellFormed schedule last hlast
        allC fixedAreTop presentations epsilon fixed freeOther fixedOther hQ
      exact (lintegral_map hQ hreader).symm.trans fiber
    _ = ∫⁻ freeOther : CF, ∫⁻ free, ∫⁻ remainder, Q (free, remainder)
        ∂retainedFixedTopKernel fixedSchedule fixedPath (fixedPresentations presentations)
          epsilon (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed free)
        ∂backwardRegularStateKernel freeSchedule freePath (freePresentations presentations)
          epsilon ((topSplit freePath).symm
            (terminalFreeFixedTop data wellFormed schedule last hlast fixed, freeOther))
        ∂(volume : Measure CF) := by
      apply lintegral_congr
      intro freeOther
      exact lintegral_fixedComplement_freeStep data wellFormed schedule last hlast fixedAreTop
        presentations epsilon fixed freeOther hQ
    _ = ∫⁻ free, ∫⁻ remainder, Q (free, remainder)
        ∂retainedFixedTopKernel fixedSchedule fixedPath (fixedPresentations presentations)
          epsilon (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed free)
        ∂retainedFixedTopKernel freeSchedule freePath (freePresentations presentations) epsilon
          (terminalFreeFixedTop data wellFormed schedule last hlast fixed) :=
      (lintegral_retainedFixedTopKernel freeSchedule freePath (freePresentations presentations)
        epsilon (terminalFreeFixedTop data wellFormed schedule last hlast fixed) hH).symm
    _ = _ := (lintegral_terminalNativeCutKernel data wellFormed schedule last hlast fixedAreTop
      presentations epsilon fixed hQ).symm

/-- The true original retained-top source image equals the independently
defined actual cut composition. No source-measure equality is a premise. -/
theorem retainedFixedTopKernel_map_terminalNativeCut
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence) :
    (retainedFixedTopKernel (d := d) schedule wellFormed.linePathWellFormed
      presentations epsilon fixed).map (J ∘ R) =
      terminalNativeCutKernel data wellFormed schedule last hlast fixedAreTop
        presentations epsilon fixed := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  exact lintegral_retainedFixedTop_terminalNativeCut data wellFormed schedule last hlast
    fixedAreTop presentations allC epsilon fixed hQ

end

end Boltzmann.Molecule.TerminalNativeCutMeasure
