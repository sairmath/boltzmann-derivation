module

public import Boltzmann.Molecule.Definition814GeneralCutStarTimeChart
public import Boltzmann.Molecule.Definition73FullRetainedTopSource
public import Boltzmann.Molecule.Definition73ResidualDiracCompactTransfer
public import Boltzmann.Molecule.Definition814TerminalNativeCutMeasure
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Derived compact real L1 and the actual terminal cut Bochner formula

The original full-real regular source already integrates every continuous
compact real test. Exact source and cut pushforwards, together with the
pointwise SAME-Q star/time readback, transfer this genuine L1 theorem to
the independently constructed native cut measure. Output L1 is proved,
not assumed and not inferred from ambient compact support of a function
which ignores new fixed coordinates.

The resulting signed integral uses the actual free output outside its
actual fixed output, supplied with copied phases from that SAME free raw
state. Inner L1 is derived almost everywhere and the outer integral is L1.
The final theorem retains the existing real associated functional and
both literal epsilon factors. Only the ORIGINAL molecule is full.

Scope remains positive dimension/radius, all-C, one terminal atom, regular
source, continuous compact ORIGINAL test. No unrestricted Delta, general
mixed fixed-end disintegration, or noncompact physical L1 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.FullTerminalCompactIntegral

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

/-- Compactness is assumed only on the ORIGINAL test. Integrability of
its exact two-output pullback is derived under the independent cut law. -/
theorem integrable_terminalNativeCut_of_full_compact
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    Integrable (fun pair : SF × SR => Q ((C).symm
      ((definition73RestrictStarPhase d (Free) pair.1.1, pair.1.2),
        (definition73RestrictStarPhase d (Fixed) pair.2.1, pair.2.2))))
      (terminalNativeCutKernel data wellFormed schedule last hlast
        (full_fixedAreTop hfull) presentations epsilon fixed) := by
  have originalL1 := integrable_definition73FullRegularAssociatedMeasure_compact
    schedule hfull wellFormed.linePathWellFormed presentations epsilon Q hQ hcompact
  have mappedL1 : Integrable Q
      ((retainedFixedTopKernel schedule wellFormed.linePathWellFormed presentations
        epsilon fixed).map (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
          (definition73RestrictStarPhase d M state.1, state.2))) := by
    rw [retainedFixedTopKernel_map_star_of_full
      schedule hfull wellFormed.linePathWellFormed presentations hd hepsilon fixed]
    exact originalL1
  have rawL1 := mappedL1.comp_measurable (measurable_restrictStarTime d M)
  let test : SF × SR → ℝ := fun pair => Q ((C).symm
    ((definition73RestrictStarPhase d (Free) pair.1.1, pair.1.2),
      (definition73RestrictStarPhase d (Fixed) pair.2.1, pair.2.2)))
  have htest : Measurable test := hQ.measurable.comp ((C).symm.measurable.comp
    (((measurable_restrictStarTime d (Free)).comp measurable_fst).prodMk
      ((measurable_restrictStarTime d (Fixed)).comp measurable_snd)))
  have hreader : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed chosen).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic chosen d)
  change Integrable test _
  rw [← retainedFixedTopKernel_map_terminalNativeCut data wellFormed schedule last hlast
    (full_fixedAreTop hfull) presentations allC epsilon fixed]
  apply (integrable_map_measure htest.aestronglyMeasurable hreader.aemeasurable).mpr
  apply rawL1.congr
  exact Filter.Eventually.of_forall fun state =>
    (generalCut_sameQ_restrictStarTime data wellFormed chosen Q state).symm

/-- The genuine joint L1 theorem supplies inner L1 almost everywhere and
outer L1. No claim is made for every arbitrary free raw state. -/
theorem terminalNativeCut_full_compact_fiber_integrability
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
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
  have jointL1 := integrable_terminalNativeCut_of_full_compact data wellFormed schedule
    last hlast allC hfull presentations hd hepsilon fixed Q hQ hcompact
  change Integrable _
    ((terminalFreeNativeKernel data wellFormed schedule last hlast presentations epsilon ⊗ₖ
      terminalFixedNativeKernel data wellFormed schedule last
        (full_fixedAreTop hfull) presentations epsilon) fixed) at jointL1
  exact ⟨jointL1.ae_of_compProd, jointL1.integral_compProd⟩

/-- Signed Bochner formula for the existing ORIGINAL full regular measure;
all needed integrability follows from original compact continuity. -/
theorem integral_fullRegularAssociatedMeasure_terminalCut_compact
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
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
  have htest : Measurable test := hQ.measurable.comp ((C).symm.measurable.comp
    (((measurable_restrictStarTime d (Free)).comp measurable_fst).prodMk
      ((measurable_restrictStarTime d (Fixed)).comp measurable_snd)))
  have hreader : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed chosen).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic chosen d)
  have jointL1 := integrable_terminalNativeCut_of_full_compact data wellFormed schedule
    last hlast allC hfull presentations hd hepsilon fixed Q hQ hcompact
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
        hQ.measurable.aestronglyMeasurable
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
theorem fullRegularAssociatedIntegral_terminalCut_compact
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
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
  rw [integral_fullRegularAssociatedMeasure_terminalCut_compact data wellFormed schedule
    last hlast allC hfull presentations hd hepsilon fixed Q hQ hcompact,
    ← generalCutOutput_associatedEpsilonFactor_mul data wellFormed chosen d hepsilon.ne',
    mul_assoc, integral_const_mul]

end

end Boltzmann.Molecule.FullTerminalCompactIntegral
