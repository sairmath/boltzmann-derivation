module

public import Boltzmann.Molecule.Definition814TerminalMeasurableIntegral
public import Boltzmann.HardSphere.Definition57InitialLiteralRegularIntegrability

/-!
# The paper's literal input under the actual terminal cut

Locked source: arXiv:2408.07818v3, (7.8), (8.3)--(8.4) and Remark 8.15,
printed pages 64--75. The original literal density, initial-link factor,
minus shift and whole time-domain indicator are preserved. Its actual cut
L1 is equivalent to the original ordinary-bottom event-weight L1, with no
compactness assumption. The genuine normalized initial source discharges
that L1 condition and bounds the actual normalized iterated cut integral.

Only the terminal singleton all-C regular-source case is asserted. The
positive-time analytic estimate and physical event identity remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalLiteralIntegral

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOutputNormalization
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutOutputKernelComposition GeneralCutStarTimeChart
open TerminalCutSchedule TerminalCutTopCoordinates TerminalFreeFixedBoundary
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open RetainedFixedTopDisintegration TerminalNativeCutKernel TerminalNativeCutMeasure
open FullRetainedTopSource TerminalMeasurableIntegral
open scoped ProbabilityTheory

noncomputable section

private theorem full_fixedAreTop {M : RawIncidence} (hfull : M.IsFull)
    (edge : M.Edge) (fixed : edge ∈ M.fixedEndEdges) : M.IsTopEnd edge := by
  exact False.elim (((M.isFull_iff_no_fixedEnd).mp hfull edge)
    ((M.mem_fixedEndEdges edge).mp fixed))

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


variable (lowest : 1 ≤ data.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling data.incidence)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
  {epsilon : ℝ}
  (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)

local notation "literalQ" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)

/-- Cut L1 for the actual equation-(7.8) input is equivalent to its exact
original bottom-event condition, not a stronger whole-space condition. -/
theorem integrable_terminalLiteralCut_iff_bottomEvent
    (hd : 0 < d) (hepsilon : 0 < epsilon) (fixed : FixedTopPhase d M) :
    Integrable (fun pair : SF × SR => literalQ ((C).symm
      ((definition73RestrictStarPhase d (Free) pair.1.1, pair.1.2),
        (definition73RestrictStarPhase d (Fixed) pair.2.1, pair.2.2))))
      (terminalNativeCutKernel data wellFormed schedule last hlast
        (full_fixedAreTop hfull) presentations epsilon fixed) ↔
      IntegrableOn (definition73LiteralEquation78BottomWeight
        lowest labels tau fA initialLinks)
        (definition73RegularTimeExtensionBottomSet presentations epsilon
          (definition73RealAssociatedTimeDomain data.layers tau))
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  have hQ := measurable_definition73RealTimeZeroExtension
    (measurable_definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
  have cutIff := integrable_terminalNativeCut_iff_original data wellFormed schedule
    last hlast allC hfull presentations hd hepsilon fixed literalQ hQ
  have sourceIff :=
    schedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
      hfull lowest labels tau fA initialLinks presentations
  have sameBottomEnumeration : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameBottomEnumeration] at sourceIff
  exact cutIff.trans sourceIff

/-- The actual literal real associated functional has the native iterated
formula under exactly the equivalent original bottom-event L1 condition. -/
theorem fullRegularAssociatedIntegral_terminalLiteralCut_of_bottomEvent
    (hd : 0 < d) (hepsilon : 0 < epsilon) (fixed : FixedTopPhase d M)
    (hweight : IntegrableOn (definition73LiteralEquation78BottomWeight
      lowest labels tau fA initialLinks)
      (definition73RegularTimeExtensionBottomSet presentations epsilon
        (definition73RealAssociatedTimeDomain data.layers tau))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))) :
    schedule.definition73FullRegularAssociatedIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon literalQ =
      definition73AssociatedEpsilonFactor d (Free) epsilon *
        (∫ free, definition73AssociatedEpsilonFactor d (Fixed) epsilon *
          (∫ remainder, literalQ ((C).symm
            ((definition73RestrictStarPhase d (Free) free.1, free.2),
              (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2)))
            ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
              (outputFixedTopFromFreeState data wellFormed chosen false
                (full_fixedAreTop hfull) fixed free))
          ∂retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
            (terminalFreeFixedTop data wellFormed schedule last hlast fixed)) := by
  have hQ := measurable_definition73RealTimeZeroExtension
    (measurable_definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
  have sourceIff :=
    schedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
      hfull lowest labels tau fA initialLinks presentations
  have sameBottomEnumeration : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameBottomEnumeration] at sourceIff
  apply fullRegularAssociatedIntegral_terminalCut data wellFormed schedule last hlast
    allC hfull presentations hd hepsilon fixed literalQ hQ
  exact sourceIff.mpr hweight

/-- At the genuine zero bottom times, normalized initial data PROVE the
cut-space integrability; no event or original L1 is an extra parameter. -/
theorem integrable_terminalLiteralCut_of_initial
    (hd : 0 < d) (hepsilon : 0 < epsilon) (small : epsilon ≤ 1)
    (fixed : FixedTopPhase d M)
    (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (initial : ∀ z, fA 0 z = (f0 z).toReal)
    (bottomTime : ∀ edge : data.incidence.BottomEnd,
      definition73BottomEndStartTime lowest tau edge = 0) :
    Integrable (fun pair : SF × SR => literalQ ((C).symm
      ((definition73RestrictStarPhase d (Free) pair.1.1, pair.1.2),
        (definition73RestrictStarPhase d (Fixed) pair.2.1, pair.2.2))))
      (terminalNativeCutKernel data wellFormed schedule last hlast
        (full_fixedAreTop hfull) presentations epsilon fixed) := by
  have sourceL1 :=
    schedule.definition73FullRegularAssociatedIntegral_initial_integrable_and_le
      hfull lowest labels tau fA initialLinks presentations f0 initial bottomTime hepsilon small
  exact (integrable_terminalNativeCut_iff_original data wellFormed schedule last hlast
    allC hfull presentations hd hepsilon fixed literalQ
    (measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input
        hfull lowest labels tau fA initialLinks))).mpr sourceL1.1

/-- The initial-source bound transfers to the ACTUAL normalized native
iterated integral, retaining each output factor and the original bound. -/
theorem terminalLiteralNormalizedIntegral_le_of_initial
    (hd : 0 < d) (hepsilon : 0 < epsilon) (small : epsilon ≤ 1)
    (fixed : FixedTopPhase d M)
    (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (initial : ∀ z, fA 0 z = (f0 z).toReal)
    (bottomTime : ∀ edge : data.incidence.BottomEnd,
      definition73BottomEndStartTime lowest tau edge = 0) :
    definition73AssociatedEpsilonFactor d (Free) epsilon *
        (∫ free, definition73AssociatedEpsilonFactor d (Fixed) epsilon *
          (∫ remainder, literalQ ((C).symm
            ((definition73RestrictStarPhase d (Free) free.1, free.2),
              (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2)))
            ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
              (outputFixedTopFromFreeState data wellFormed chosen false
                (full_fixedAreTop hfull) fixed free))
          ∂retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
            (terminalFreeFixedTop data wellFormed schedule last hlast fixed)) ≤
      definition73AssociatedEpsilonFactor d M epsilon := by
  have sourceFacts :=
    schedule.definition73FullRegularAssociatedIntegral_initial_integrable_and_le
      hfull lowest labels tau fA initialLinks presentations f0 initial bottomTime hepsilon small
  have formula := fullRegularAssociatedIntegral_terminalCut data wellFormed schedule last hlast
    allC hfull presentations hd hepsilon fixed literalQ
    (measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input
        hfull lowest labels tau fA initialLinks)) sourceFacts.1
  exact formula.symm.trans_le sourceFacts.2

end

end Boltzmann.Molecule.TerminalLiteralIntegral
