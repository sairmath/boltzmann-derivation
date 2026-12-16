module

public import Boltzmann.Molecule.Definition814TerminalNativeCutMeasure
public import Boltzmann.Molecule.Definition814GeneralCutStarTimeChart
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# Exact normalized SAME-Q star/time identity for the terminal all-C cut

At EVERY original supplied fixed-top tuple, multiply the genuine original
retained-top raw integral by its EXISTING Definition 7.3 epsilon factor.
The result is the free output's OWN normalized integral outside the fixed
output's OWN normalized integral, using the exact original-to-output star
and real-time chart and the SAME arbitrary joint nonnegative observable.

Original fixed ends are explicitly top ends. The selected set is one actual
terminal atom and all original atoms are C atoms. Epsilon is positive, while
the natural dimension is arbitrary. No fullness, L1, positive-mass, source
identity or independence premise is added. All empty carriers, original
fixed parameters and real atom clocks are retained, without mass division.

These are star/time tests of the independently constructed retained-top
regular backward kernels. This does not identify unrestricted Delta, impose
general fixed-bottom conditioning, or claim all of Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalNormalizedStarIntegral

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOutputNormalization
open GeneralCutOutputKernelComposition GeneralCutStarTimeChart
open TerminalCutSchedule TerminalCutTopCoordinates
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding TerminalFreeFixedBoundary
open RetainedFixedTopDisintegration TerminalNativeCutKernel TerminalNativeCutMeasure
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The already existing raw-to-integrated reader, displayed literally.
No full-edge/star identification or arbitrary fixed-slice measure is used. -/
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
local notation "C" => generalCutOutputRealAssociatedMeasurableEquiv data wellFormed chosen d
local notation "J" => generalCutJointOutputState (d := d) data wellFormed chosen
local notation "R" => generalCutOriginalState (d := d)
  wellFormed.linePathWellFormed wellFormed.parentAcyclic chosen

include allC

/-- Literal Definition 7.3 factors in free-outer/fixed-inner order. The
SAME full original observable is recovered through the actual inverse
star/time chart, including nonfactorized indicators and cross-side links. -/
theorem lintegral_terminalNormalizedStarIntegral
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (fixed : FixedTopPhase d M)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q (definition73RestrictStarPhase d M state.1, state.2)
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
          presentations epsilon fixed) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        (∫⁻ free,
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) *
            (∫⁻ remainder, Q ((C).symm
              ((definition73RestrictStarPhase d (Free) free.1, free.2),
                (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2)))
              ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
                (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed free))
          ∂retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
            (terminalFreeFixedTop data wellFormed schedule last hlast fixed)) := by
  let test : SF × SR → ℝ≥0∞ := fun pair => Q ((C).symm
    ((definition73RestrictStarPhase d (Free) pair.1.1, pair.1.2),
      (definition73RestrictStarPhase d (Fixed) pair.2.1, pair.2.2)))
  have htest : Measurable test := hQ.comp ((C).symm.measurable.comp
    (((measurable_restrictStarTime d (Free)).comp measurable_fst).prodMk
      ((measurable_restrictStarTime d (Fixed)).comp measurable_snd)))
  have hreader : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed chosen).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic chosen d)
  let inner : SF → ℝ≥0∞ := fun free => ∫⁻ remainder, test (free, remainder)
    ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
      (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed free)
  let freeLaw := retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
    (terminalFreeFixedTop data wellFormed schedule last hlast fixed)
  have transported :=
    (lintegral_map (μ := retainedFixedTopKernel schedule wellFormed.linePathWellFormed
      presentations epsilon fixed) htest hreader).symm.trans
      ((lintegral_retainedFixedTop_terminalNativeCut data wellFormed schedule last
        hlast fixedAreTop presentations allC epsilon fixed htest).trans
        (lintegral_terminalNativeCutKernel data wellFormed schedule last hlast fixedAreTop
          presentations epsilon fixed htest))
  have rawIdentity :
      (∫⁻ state, Q (definition73RestrictStarPhase d M state.1, state.2)
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
          presentations epsilon fixed) = ∫⁻ free, inner free ∂freeLaw := by
    calc
      _ = ∫⁻ state, test ((J ∘ R) state)
          ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
            presentations epsilon fixed := by
        apply lintegral_congr
        intro state
        exact (generalCut_sameQ_restrictStarTime data wellFormed chosen Q state).symm
      _ = _ := transported
  have hfactorFree : 0 ≤ definition73AssociatedEpsilonFactor d (Free) epsilon :=
    le_of_lt (zpow_pos hepsilon _)
  have hfactor : ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) := by
    rw [← generalCutOutput_associatedEpsilonFactor_mul data wellFormed chosen d hepsilon.ne',
      ENNReal.ofReal_mul hfactorFree]
  rw [rawIdentity, hfactor, mul_assoc]
  exact congrArg
    (fun value : ℝ≥0∞ =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) * value)
    (lintegral_const_mul' (μ := freeLaw)
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon))
      inner ENNReal.ofReal_ne_top).symm

end

end Boltzmann.Molecule.TerminalNormalizedStarIntegral
