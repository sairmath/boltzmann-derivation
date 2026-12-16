module

public import Boltzmann.Molecule.Definition814TerminalNativeCutMeasure
public import Boltzmann.Molecule.Definition814GeneralCutStarTimeChart

/-!
# Literal star/time pushforwards of the two actual terminal output laws

At every supplied original fixed-top tuple, the original retained-top law,
read in its literal integrated star phases and signed real clocks, equals
the free-outer/fixed-inner integral of the SAME original joint observable.
Both output measures are the literal star/time pushforwards of their OWN
retained-fixed-top laws. The fixed output's supplied boundary is read from
that SAME free star assignment, not from an arbitrary raw representative.

The selected atom is the actual terminal singleton, every original atom
is C, and the original fixed ends are explicitly top ends. Epsilon is any
real number and dimension any natural number. No fullness, source-law
identity premise, positivity, integrability or probability normalization
is introduced. Zero and infinite masses and empty coordinate carriers
are preserved. The result does not identify unrestricted Delta, general
fixed-bottom fibers, general cuts or the whole of Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalStarKernelComposition

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume
open GeneralCutOutputKernelComposition GeneralCutStarTimeChart
open TerminalCutSchedule TerminalCutTopCoordinates
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding TerminalFreeFixedBoundary
open RetainedFixedTopDisintegration TerminalNativeCutKernel TerminalNativeCutMeasure
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Change each output coordinate without losing a measurable dependent
input for the inner law. The observable is genuinely joint. -/
private theorem lintegral_nested_pushforward
    {A S B T P : Type*}
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace B]
    [MeasurableSpace T] [MeasurableSpace P]
    (mu : Measure A) (kernel : Kernel P B) [IsSFiniteKernel kernel]
    (readOuter : A → S) (hOuter : Measurable readOuter)
    (readInner : B → T) (hInner : Measurable readInner)
    (input : S → P) (hInput : Measurable input)
    {Q : S × T → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ outer, ∫⁻ inner, Q (readOuter outer, readInner inner)
      ∂kernel (input (readOuter outer)) ∂mu) =
      ∫⁻ outer, ∫⁻ inner, Q (outer, inner)
        ∂(kernel (input outer)).map readInner ∂mu.map readOuter := by
  let transported : Kernel S T := (kernel.map readInner).comap input hInput
  letI : IsSFiniteKernel transported := by
    dsimp only [transported]
    infer_instance
  have hIntegral : Measurable
      (fun outer => ∫⁻ inner, Q (outer, inner) ∂(kernel (input outer)).map readInner) := by
    have h : Measurable (fun outer => ∫⁻ inner, Q (outer, inner) ∂transported outer) :=
      hQ.lintegral_kernel_prod_right'
    simpa only [transported, Kernel.comap_apply, Kernel.map_apply _ hInner] using h
  rw [lintegral_map hIntegral hOuter]
  apply lintegral_congr
  intro outer
  exact (lintegral_map
    (hQ.comp (measurable_const.prodMk measurable_id)) hInner).symm

/-- Literal star restriction together with the unchanged signed clocks. -/
private theorem measurable_restrictStarTime (d : ℕ) (M : RawIncidence) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (definition73RestrictStarPhase d M state.1, state.2)) :=
  ((measurable_definition73RestrictStarPhase d M).comp measurable_fst).prodMk measurable_snd

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "M" => data.incidence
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
local notation "freePresentations" => terminalFreePresentations data wellFormed schedule last presentations
local notation "fixedPresentations" => terminalFixedPresentations data wellFormed schedule last presentations
local notation "SF" => Definition73AllEdgeRealAssociatedVariables d (Free)
local notation "SR" => Definition73AllEdgeRealAssociatedVariables d (Fixed)
local notation "ZF" => Definition73RealAssociatedVariables d (Free)
local notation "ZR" => Definition73RealAssociatedVariables d (Fixed)
local notation "C" => generalCutOutputRealAssociatedMeasurableEquiv data wellFormed chosen d
local notation "J" => generalCutJointOutputState (d := d) data wellFormed chosen
local notation "R" => generalCutOriginalState (d := d)
  wellFormed.linePathWellFormed wellFormed.parentAcyclic chosen

include allC

/-- SAME arbitrary original star/time observable, in the exact free-outer
and fixed-inner order, with the fixed-side input read directly from the
actual outer star assignment and the unchanged original fixed tuple. -/
theorem lintegral_terminalStarKernelComposition
    (epsilon : ℝ) (fixed : FixedTopPhase d M)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state
      ∂(retainedFixedTopKernel schedule wellFormed.linePathWellFormed
        presentations epsilon fixed).map
          (fun raw => (definition73RestrictStarPhase d M raw.1, raw.2))) =
      ∫⁻ free, ∫⁻ remainder, Q ((C).symm (free, remainder))
        ∂(retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
          (outputFixedTopFromFree data wellFormed chosen false fixedAreTop fixed free.1)).map
            (fun raw => (definition73RestrictStarPhase d (Fixed) raw.1, raw.2))
        ∂(retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
          (terminalFreeFixedTop data wellFormed schedule last hlast fixed)).map
            (fun raw => (definition73RestrictStarPhase d (Free) raw.1, raw.2)) := by
  let readFree : SF → ZF := fun raw =>
    (definition73RestrictStarPhase d (Free) raw.1, raw.2)
  let readFixed : SR → ZR := fun raw =>
    (definition73RestrictStarPhase d (Fixed) raw.1, raw.2)
  have hReadFree : Measurable readFree := measurable_restrictStarTime d (Free)
  have hReadFixed : Measurable readFixed := measurable_restrictStarTime d (Fixed)
  let joint : ZF × ZR → ℝ≥0∞ := fun pair => Q ((C).symm pair)
  have hJoint : Measurable joint := hQ.comp (C).symm.measurable
  let test : SF × SR → ℝ≥0∞ := fun pair => joint (readFree pair.1, readFixed pair.2)
  have hTest : Measurable test := hJoint.comp
    ((hReadFree.comp measurable_fst).prodMk (hReadFixed.comp measurable_snd))
  have hReader : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed chosen).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic chosen d)
  let freeLaw : Measure SF :=
    retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
      (terminalFreeFixedTop data wellFormed schedule last hlast fixed)
  let fixedKernel : Kernel (FixedTopPhase d (Fixed)) SR :=
    retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
  letI : IsSFiniteKernel fixedKernel :=
    isSFiniteKernel_retainedFixedTopKernel (d := d)
      fixedSchedule fixedPath fixedPresentations epsilon
  let input : ZF → FixedTopPhase d (Fixed) := fun free =>
    outputFixedTopFromFree data wellFormed chosen false fixedAreTop fixed free.1
  have hInput : Measurable input :=
    (measurable_outputFixedTopFromFree data wellFormed chosen false fixedAreTop).comp
      (measurable_const.prodMk measurable_fst)
  have transported :=
    (lintegral_map (μ := retainedFixedTopKernel schedule wellFormed.linePathWellFormed
      presentations epsilon fixed) hTest hReader).symm.trans
      ((lintegral_retainedFixedTop_terminalNativeCut data wellFormed schedule last
        hlast fixedAreTop presentations allC epsilon fixed hTest).trans
        (lintegral_terminalNativeCutKernel data wellFormed schedule last hlast fixedAreTop
          presentations epsilon fixed hTest))
  calc
    _ = ∫⁻ state, Q (definition73RestrictStarPhase d M state.1, state.2)
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
          presentations epsilon fixed :=
      lintegral_map hQ (measurable_restrictStarTime d M)
    _ = ∫⁻ state, test ((J ∘ R) state)
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
          presentations epsilon fixed := by
      apply lintegral_congr
      intro state
      exact (generalCut_sameQ_restrictStarTime data wellFormed chosen Q state).symm
    _ = ∫⁻ free, ∫⁻ remainder, joint (readFree free, readFixed remainder)
        ∂fixedKernel (input (readFree free)) ∂freeLaw := transported
    _ = _ := lintegral_nested_pushforward freeLaw fixedKernel readFree hReadFree
      readFixed hReadFixed input hInput hJoint

end

end Boltzmann.Molecule.TerminalStarKernelComposition
