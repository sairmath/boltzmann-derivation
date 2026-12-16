module

public import Boltzmann.Estimates.ActualNormalOExternalClockBox

/-!
# One actual normal-O clock gain retaining a second original clock window

The first original clock window is consumed by the existing own-native
unit estimate. The second window involves two
actual retained free atoms and remains in the SAME next graph/box/clock/cap
trace. Both original clocks are read through the actual recovery map;
own-kernel free readback supplies the off-retained-window zero argument.

The arbitrary full-real event may be enlarged, but the second clock
window is not dropped. No finite continuation, source-AE transfer,
support/matching premise, second local estimate or physical-goodness
classification is supplied. Each existing fixed-child epsilon factor is
consumed once. This is one O constructor, not a whole-word gain product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualNormalORetainedClockBox

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open GeneralCutRecoveredOutputCoordinates
open ActualGeneralFreeFullness ActualNativeFreeSpine ActualNativeKeptFreeReadback
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualUnweightedFluxDomination ActualMixedCommonScalar
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualNormalOExternalClock ActualRecoveredClockCapDescent
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- Consume the first original-clock window while retaining the literal
window between `other` and `later` in the next actual free state. For a
second kept node, use its site for `other` and its actual free-atom image
for `later`. No local mass bound for the second window is assumed or consumed. -/
theorem normalKeep_retained_clock_box_graph_bound
    (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (choices : Choices next) (orientations : Orientations next)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (hL : 0 ≤ L)
    (other later : (A).incidence.Atom) (upsilon laterUpsilon : ℝ)
    (center : source.incidence.Edge → Position d)
    (radius : source.incidence.Edge → ℝ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (theta : Angles next d) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
      {output | (parameterProjection (.normalKeep deletion shape free next) d theta, output) ∈
          readbackGraph (.normalKeep deletion shape free next) choices orientations full d
            epsilon presentations ∧
        output ∈ edgePositionBox source.incidence center radius ∧
        output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
        |output.2 deletion.site.atom - output.2
          (generalCutOutputAtomEquiv source wf S true other).val| ≤ epsilon ^ upsilon ∧
        |output.2 (generalCutOutputAtomEquiv source wf S true other).val -
          output.2 (generalCutOutputAtomEquiv source wf S true later).val| ≤
            epsilon ^ laterUpsilon ∧
        chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta, state) ∈
          readbackGraph next choices orientations
            (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations ∧
        state ∈ edgePositionBox (A).incidence
          (center ∘ originalFreeEdge source wf S full)
          (radius ∘ originalFreeEdge source wf S full) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
        (∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧
        |state.2 other - state.2 later| ≤ epsilon ^ laterUpsilon}
    normalizedUnweightedTracePairing (.normalKeep deletion shape free next)
        choices full d epsilon theta
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * epsilon ^ upsilon) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) L)) *
      normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull source wf S full) d epsilon theta
        (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
  classical
  intro chart whole inherited
  let unit : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {output | output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      ∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L}
  let good : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {output | output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
      |output.2 deletion.site.atom - output.2
        (generalCutOutputAtomEquiv source wf S true other).val| ≤ epsilon ^ upsilon}
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * epsilon ^ upsilon) *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) L)
  have finite : c ≠ ∞ := by
    dsimp only [c]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)) measure_closedBall_lt_top.ne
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
    have otherRead := recoverOriginalCutPair_free_time source wf S pair other
    have laterRead := recoverOriginalCutPair_free_time source wf S pair later
    rw [recovery] at otherRead laterRead
    have retained := member.2.2.2.2.2.1
    rw [otherRead, laterRead] at retained
    exact ⟨graph, box, clocksCap.1, clocksCap.2, retained⟩
  have kernelBound (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂normalStepKernel deletion full shape d epsilon state) ≤
        c * inherited.indicator (fun _ => (1 : ℝ≥0∞)) state := by
    by_cases inside : state ∈ inherited
    · rw [Set.indicator_of_mem inside, mul_one]
      apply le_trans _ (normalStepKernel_original_external_clock_unit_bound
        deletion full shape hd he tau L hL other upsilon state)
      apply mul_le_mul_right
      apply lintegral_mono
      intro output
      by_cases member : output ∈ whole
      · have bounded : output ∈ good :=
          ⟨member.2.2.1, member.2.2.2.1, member.2.2.2.2.1⟩
        rw [Set.indicator_of_mem member, Set.indicator_of_mem bounded]
      · rw [Set.indicator_of_notMem member]
        exact bot_le
    · have zero : (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂normalStepKernel deletion full shape d epsilon state) = 0 := by
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [ae_normalStepKernel_freeReader deletion full d epsilon shape state]
          with output readback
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
          ∂normalStepKernel deletion full shape d epsilon obs.2) ≤
    c * normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2)
  calc
    _ ≤ normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull source wf S full) d epsilon theta
        (fun obs => c * inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) :=
      normalizedUnweightedTracePairing_mono next d epsilon
        (generalCutOutput_free_isFull source wf S full) choices theta _ _
        (fun obs => kernelBound obs.2)
    _ = _ := normalizedUnweightedTracePairing_const_mul next d epsilon c finite
      (generalCutOutput_free_isFull source wf S full) choices theta _

end

end Boltzmann.Estimates.ActualNormalORetainedClockBox
