module

public import Boltzmann.Estimates.ActualFreeSpatialBoxDescent
public import Boltzmann.Molecule.ActualMixedTwoUnitKernel
public import Boltzmann.Molecule.ActualRecoveredClockCapDescent
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent
public import Boltzmann.Molecule.ActualMixedCommonScalar

/-!
# One actual mixed-two O step retains CURRENT spatial boxes

The genuine mixedTwo constructor keeps its original upper/lower ports
and fixed-side proofs. Its normalized
kernel has mass at most one, including zero fibers, by C2503.

The current actual graph, edgewise box, complete strict signed-clock/cap
test and arbitrary full-real event remain on the left. Their actual free
reader obeys the SAME next graph, clocks and cap, and exactly the current
center/radius fields composed with originalFreeEdge. The kernel's OWN
free-reader law proves the outside integral zero, without transferring an
ambient AE statement to its copied fiber.

The child epsilon factor occurs exactly once in the original trace and is
already included in the unit bound. No positivity, measurable-event,
finite-tail, support or readback premise is added. The next trace may still
be infinite; this is one constructor inequality, not a whole-word or sharp
(9.77) estimate, physical coverage or an angular-integral bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualMixedTwoBoxTrace

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open ActualGeneralFreeFullness ActualNativeFreeSpine ActualNativeKeptFreeReadback
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualUnweightedFluxDomination ActualMixedCommonScalar
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualMixedTwoUnitKernel ActualRecoveredClockCapDescent
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- Eliminate the genuine mixedTwo block with coefficient one, retaining
the SAME tail graph and whole clock/cap test and the exact pullback of the
CURRENT edge boxes. The original event is enlarged, not renamed. -/
theorem mixedTwo_box_graph_bound
    (full : source.IsFull)
    (shape : (B).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (B).incidence.Port)
    (upperSide : (B).incidence.portSide upper = .top)
    (lowerSide : (B).incidence.portSide lower = .bottom)
    (upperFixed : (B).incidence.edgeForm ((B).incidence.portEdge upper) = .nonemptyEnd .fixed)
    (lowerFixed : (B).incidence.edgeForm ((B).incidence.portEdge lower) = .nonemptyEnd .fixed)
    (free : CutTree (A) (awf)) (next : Selection free)
    (choices : Choices next) (orientations : Orientations next)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
    (center : source.incidence.Edge → Position d)
    (radius : source.incidence.Edge → ℝ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (theta : Angles next d) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
      {output | (parameterProjection (.mixedTwo deletion shape upper lower
          upperSide lowerSide upperFixed lowerFixed free next) d theta, output) ∈
          readbackGraph (.mixedTwo deletion shape upper lower
            upperSide lowerSide upperFixed lowerFixed free next)
            choices orientations full d epsilon presentations ∧
        output ∈ edgePositionBox source.incidence center radius ∧
        output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧ chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta, state) ∈
          readbackGraph next choices orientations
            (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations ∧
        state ∈ edgePositionBox (A).incidence
          (center ∘ originalFreeEdge source wf S full)
          (radius ∘ originalFreeEdge source wf S full) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
        ∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
    normalizedUnweightedTracePairing (.mixedTwo deletion shape upper lower
        upperSide lowerSide upperFixed lowerFixed free next) choices full d epsilon theta
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull source wf S full) d epsilon theta
        (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
  classical
  intro chart whole inherited
  let unit : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {output | output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      ∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L}
  have pointwise (output : Definition73AllEdgeRealAssociatedVariables d source.incidence)
      (member : output ∈ whole) : freeReader source wf S d output ∈ inherited := by
    have box := freeReader_mem_pullback_positionBox source wf S full
      center radius output member.2.1
    have regular := ActualRawTerminalFreeDescent.freeReader_regularContact
      source wf S d epsilon output presentations childPresentations member.1.1
    have graph : (parameterProjection next d theta, freeReader source wf S d output) ∈
        readbackGraph next choices orientations
          (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations :=
      ⟨regular, member.1.2⟩
    let pair := generalCutJointOutputState source wf S
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S output)
    have recovery := recoverOriginalCutPair_read source wf S d output
    change recoverOriginalCutPair source wf S d pair = output at recovery
    have wholeUnit : recoverOriginalCutPair source wf S d pair ∈ unit := by
      rw [recovery]
      exact ⟨member.2.2.1, member.2.2.2.1⟩
    have clocksCap := recovered_clock_cap_mem_free source wf S full tau L
      pair.1 pair.2 wholeUnit
    exact ⟨graph, box, clocksCap⟩
  have kernelBound (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon state) ≤
        inherited.indicator (fun _ => (1 : ℝ≥0∞)) state := by
    by_cases inside : state ∈ inherited
    · rw [Set.indicator_of_mem inside]
      apply le_trans _ (mixedStepKernel_unit_bound deletion full shape upper lower
        upperSide lowerSide upperFixed lowerFixed d epsilon state)
      apply mul_le_mul_right
      apply lintegral_mono
      intro output
      by_cases member : output ∈ whole
      · rw [Set.indicator_of_mem member]
      · rw [Set.indicator_of_notMem member]
        exact bot_le
    · have zero : (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon state) = 0 := by
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [ae_mixedStepKernel_freeReader deletion full d epsilon shape
          upper lower upperSide lowerSide upperFixed lowerFixed state] with output readback
        apply Set.indicator_of_notMem
        intro member
        have retained := pointwise output member
        rw [readback] at retained
        exact inside retained
      rw [zero, Set.indicator_of_notMem inside]
      exact le_of_eq (by simp only [mul_zero])
  change normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        ∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon obs.2) ≤
    normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2)
  exact normalizedUnweightedTracePairing_mono next d epsilon
    (generalCutOutput_free_isFull source wf S full) choices theta _ _
    (fun obs => kernelBound obs.2)

end

end Boltzmann.Estimates.ActualMixedTwoBoxTrace
