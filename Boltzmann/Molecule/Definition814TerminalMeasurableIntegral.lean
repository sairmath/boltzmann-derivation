module

public import Boltzmann.Molecule.Definition814GeneralCutStarTimeChart
public import Boltzmann.Molecule.Definition73FullRetainedTopSource
public import Boltzmann.Molecule.Definition73LiteralRegularIntegrabilityEquivalence
public import Boltzmann.Molecule.Definition814TerminalNativeCutMeasure
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Original-test L1 equivalence for the actual terminal cut

Locked source: arXiv:2408.07818v3, printed pages 64--75, equations
(7.8), (8.3)--(8.4) and Remark 8.15. The paper input is measurable, not
necessarily continuous or compactly supported. The exact actual-source
maps prove an integrability EQUIVALENCE for that SAME original test and
the independent native free/fixed law. No output L1 or compactness is
assumed. Signed formulas then need only the equivalent original L1.

This is the terminal singleton all-C regular-source case, with ORIGINAL
fullness, positive dimension and radius. It does not prove the remaining
physical-event identification, positive-time density estimates,
unrestricted Delta or general Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalMeasurableIntegral

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOutputNormalization
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutOutputKernelComposition GeneralCutStarTimeChart
open TerminalCutSchedule TerminalCutTopCoordinates TerminalFreeFixedBoundary
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open RetainedFixedTopDisintegration TerminalNativeCutKernel TerminalNativeCutMeasure
open FullRetainedTopSource
open scoped ProbabilityTheory

noncomputable section

private theorem full_fixedAreTop {M : RawIncidence} (hfull : M.IsFull)
    (edge : M.Edge) (fixed : edge ∈ M.fixedEndEdges) : M.IsTopEnd edge := by
  exact False.elim (((M.isFull_iff_no_fixedEnd).mp hfull edge)
    ((M.mem_fixedEndEdges edge).mp fixed))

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
  (hfull : data.incidence.IsFull)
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

/-- The exact two-output pullback is L1 if and only if the SAME original
measurable test is L1 under the actual original regular source. -/
theorem integrable_terminalNativeCut_iff_original
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Measurable Q) :
    Integrable (fun pair : SF × SR => Q ((C).symm
      ((definition73RestrictStarPhase d (Free) pair.1.1, pair.1.2),
        (definition73RestrictStarPhase d (Fixed) pair.2.1, pair.2.2))))
      (terminalNativeCutKernel data wellFormed schedule last hlast
        (full_fixedAreTop hfull) presentations epsilon fixed) ↔
      Integrable Q (schedule.definition73FullRegularAssociatedMeasure
        hfull wellFormed.linePathWellFormed presentations epsilon) := by
  let test : SF × SR → ℝ := fun pair => Q ((C).symm
    ((definition73RestrictStarPhase d (Free) pair.1.1, pair.1.2),
      (definition73RestrictStarPhase d (Fixed) pair.2.1, pair.2.2)))
  have htest : Measurable test := hQ.comp ((C).symm.measurable.comp
    (((measurable_restrictStarTime d (Free)).comp measurable_fst).prodMk
      ((measurable_restrictStarTime d (Fixed)).comp measurable_snd)))
  have hreader : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed chosen).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic chosen d)
  have readerEq : test ∘ (J ∘ R) =
      (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        Q (definition73RestrictStarPhase d M state.1, state.2)) := by
    funext state
    exact generalCut_sameQ_restrictStarTime data wellFormed chosen Q state
  have originalIff := integrable_map_measure
    (μ := retainedFixedTopKernel schedule wellFormed.linePathWellFormed
      presentations epsilon fixed)
    hQ.aestronglyMeasurable (measurable_restrictStarTime d M).aemeasurable
  rw [retainedFixedTopKernel_map_star_of_full schedule hfull
    wellFormed.linePathWellFormed presentations hd hepsilon fixed] at originalIff
  change Integrable test _ ↔ _
  rw [← retainedFixedTopKernel_map_terminalNativeCut data wellFormed schedule last hlast
    (full_fixedAreTop hfull) presentations allC epsilon fixed]
  have cutIff := integrable_map_measure
    (μ := retainedFixedTopKernel schedule wellFormed.linePathWellFormed
      presentations epsilon fixed)
    htest.aestronglyMeasurable hreader.aemeasurable
  rw [readerEq] at cutIff
  exact cutIff.trans originalIff.symm

/-- The genuine joint L1 theorem supplies inner L1 almost everywhere and
outer L1. No claim is made for every arbitrary free raw state. -/
theorem terminalNativeCut_fiber_integrability_of_original
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Measurable Q)
    (hL1 : Integrable Q (schedule.definition73FullRegularAssociatedMeasure
      hfull wellFormed.linePathWellFormed presentations epsilon)) :
    (∀ᵐ free ∂retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
        (terminalFreeFixedTop data wellFormed schedule last hlast fixed),
      Integrable (fun remainder : SR => Q ((C).symm
        ((definition73RestrictStarPhase d (Free) free.1, free.2),
          (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2))))
        (retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
          (outputFixedTopFromFreeState data wellFormed chosen false
            (full_fixedAreTop hfull) fixed free))) ∧
      Integrable (fun free : SF => ∫ remainder, Q ((C).symm
        ((definition73RestrictStarPhase d (Free) free.1, free.2),
          (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2)))
        ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
          (outputFixedTopFromFreeState data wellFormed chosen false
            (full_fixedAreTop hfull) fixed free))
        (retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
          (terminalFreeFixedTop data wellFormed schedule last hlast fixed)) := by
  letI := isSFiniteKernel_terminalFreeNativeKernel (d := d)
    data wellFormed schedule last hlast presentations epsilon
  letI := isSFiniteKernel_terminalFixedNativeKernel (d := d)
    data wellFormed schedule last (full_fixedAreTop hfull) presentations epsilon
  have jointL1 := (integrable_terminalNativeCut_iff_original data wellFormed schedule
    last hlast allC hfull presentations hd hepsilon fixed Q hQ).mpr hL1
  change Integrable _
    ((terminalFreeNativeKernel data wellFormed schedule last hlast presentations epsilon ⊗ₖ
      terminalFixedNativeKernel data wellFormed schedule last
        (full_fixedAreTop hfull) presentations epsilon) fixed) at jointL1
  exact ⟨jointL1.ae_of_compProd, jointL1.integral_compProd⟩

/-- Signed Bochner formula for the existing ORIGINAL full regular measure;
output integrability follows from the equivalent original-source L1. -/
theorem integral_fullRegularAssociatedMeasure_terminalCut
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Measurable Q)
    (hL1 : Integrable Q (schedule.definition73FullRegularAssociatedMeasure
      hfull wellFormed.linePathWellFormed presentations epsilon)) :
    (∫ input, Q input ∂schedule.definition73FullRegularAssociatedMeasure
      hfull wellFormed.linePathWellFormed presentations epsilon) =
      ∫ free, ∫ remainder, Q ((C).symm
        ((definition73RestrictStarPhase d (Free) free.1, free.2),
          (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2)))
        ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
          (outputFixedTopFromFreeState data wellFormed chosen false
            (full_fixedAreTop hfull) fixed free)
        ∂retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
          (terminalFreeFixedTop data wellFormed schedule last hlast fixed) := by
  let test : SF × SR → ℝ := fun pair => Q ((C).symm
    ((definition73RestrictStarPhase d (Free) pair.1.1, pair.1.2),
      (definition73RestrictStarPhase d (Fixed) pair.2.1, pair.2.2)))
  have htest : Measurable test := hQ.comp ((C).symm.measurable.comp
    (((measurable_restrictStarTime d (Free)).comp measurable_fst).prodMk
      ((measurable_restrictStarTime d (Fixed)).comp measurable_snd)))
  have hreader : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed chosen).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic chosen d)
  have jointL1 := (integrable_terminalNativeCut_iff_original data wellFormed schedule
    last hlast allC hfull presentations hd hepsilon fixed Q hQ).mpr hL1
  letI := isSFiniteKernel_terminalFreeNativeKernel (d := d)
    data wellFormed schedule last hlast presentations epsilon
  letI := isSFiniteKernel_terminalFixedNativeKernel (d := d)
    data wellFormed schedule last (full_fixedAreTop hfull) presentations epsilon
  calc
    _ = ∫ state, Q (definition73RestrictStarPhase d M state.1, state.2)
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
          presentations epsilon fixed := by
      rw [← retainedFixedTopKernel_map_star_of_full
        schedule hfull wellFormed.linePathWellFormed presentations hd hepsilon fixed]
      exact integral_map (measurable_restrictStarTime d M).aemeasurable
        hQ.aestronglyMeasurable
    _ = ∫ pair, test pair ∂terminalNativeCutKernel data wellFormed schedule last hlast
        (full_fixedAreTop hfull) presentations epsilon fixed := by
      rw [← retainedFixedTopKernel_map_terminalNativeCut data wellFormed schedule last hlast
        (full_fixedAreTop hfull) presentations allC epsilon fixed,
        integral_map hreader.aemeasurable htest.aestronglyMeasurable]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun state =>
        (generalCut_sameQ_restrictStarTime data wellFormed chosen Q state).symm
    _ = _ := ProbabilityTheory.integral_compProd jointL1

/-- The existing real associated functional has the native cut formula
with each exact output epsilon factor once and in the correct order. -/
theorem fullRegularAssociatedIntegral_terminalCut
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Measurable Q)
    (hL1 : Integrable Q (schedule.definition73FullRegularAssociatedMeasure
      hfull wellFormed.linePathWellFormed presentations epsilon)) :
    schedule.definition73FullRegularAssociatedIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon Q =
      definition73AssociatedEpsilonFactor d (Free) epsilon *
        (∫ free, definition73AssociatedEpsilonFactor d (Fixed) epsilon *
          (∫ remainder, Q ((C).symm
            ((definition73RestrictStarPhase d (Free) free.1, free.2),
              (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2)))
            ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
              (outputFixedTopFromFreeState data wellFormed chosen false
                (full_fixedAreTop hfull) fixed free))
          ∂retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
            (terminalFreeFixedTop data wellFormed schedule last hlast fixed)) := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
  rw [integral_fullRegularAssociatedMeasure_terminalCut data wellFormed schedule
    last hlast allC hfull presentations hd hepsilon fixed Q hQ hL1,
    ← generalCutOutput_associatedEpsilonFactor_mul data wellFormed chosen d hepsilon.ne',
    mul_assoc, integral_const_mul]

end

end Boltzmann.Molecule.TerminalMeasurableIntegral

