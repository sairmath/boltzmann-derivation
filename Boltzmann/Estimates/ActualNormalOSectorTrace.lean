module

public import Boltzmann.Estimates.ActualFreeOriginalPositionTube
public import Boltzmann.Molecule.ActualNormalOUnitKernel
public import Boltzmann.Molecule.ActualRecoveredClockCapDescent
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent
public import Boltzmann.Molecule.ActualMixedCommonScalar

/-!
# The actual kept O integral retains original spatial boxes and the next graph

The actual original spatial tube, horizon and free STAR boxes supply
necessary support for this genuine kept-O constructor.

This is a concrete normalKeep consumer of the original sector, original
dyadic end bounds, complete clock/cap test, arbitrary original event and
SAME readback graph. The genuine own native kernel supplies free readback.
Original contact/sector/domain derive the necessary free spatial boxes;
regularity and the parameter equation give the SAME next graph. Outside
those inherited constraints the inner integral is zero. Inside, the actual
normal-O local unit bound applies. The original event is only enlarged in
a domination, never identified with a new child physical event.

Only the extracted scalar is proved finite. Terminal classification and
finite whole-word estimates remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualNormalOSectorTrace

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open ActualGeneralFreeFullness ActualNativeFreeSpine ActualNativeKeptFreeReadback
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualUnweightedFluxDomination ActualMixedCommonScalar
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualNormalOUnitKernel ActualRecoveredClockCapDescent
open ActualBottomSectorTrace ActualFreeOriginalPositionTube
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- The literal normalKeep integral consumes derived spatial support at
the current free state, retaining original centers and the next parameter
graph, complete clocks and all-edge cap in the SAME next trace. -/
theorem normalKeep_original_sector_graph_bound
    {d : ℕ} (ctx : MainEstimateCommonContext d)
    (full : source.IsFull) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (choices : Choices next) (orientations : Orientations next)
    (hd : 0 < d) (he : 0 < ctx.parameters.epsilon)
    (alpha : source.incidence.BottomEnd → (Fin d → ℤ))
    (n : ↥source.incidence.endEdges → ℕ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (L : ℝ) (hL : 0 ≤ L) (theta : Angles next d) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
      {output | (parameterProjection (.normalKeep deletion shape free next) d theta, output) ∈
          readbackGraph (.normalKeep deletion shape free next) choices orientations full d
            ctx.parameters.epsilon presentations ∧
        output ∈ originalBottomCellSector ctx source lowest alpha ∧
        output.2 ∈ definition73RealAssociatedTimeDomain source.layers ctx.parameters.tau ∧
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
        (∀ edge : ↥source.incidence.endEdges, ‖(output.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge) ∧
        chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta, state) ∈
          readbackGraph next choices orientations
            (generalCutOutput_free_isFull source wf S full) d ctx.parameters.epsilon
            childPresentations ∧
        state ∈ freeOriginalPositionBox source wf S full ctx alpha L ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers ctx.parameters.tau ∧
        ∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
    normalizedUnweightedTracePairing (.normalKeep deletion shape free next)
        choices full d ctx.parameters.epsilon theta
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (ctx.parameters.tau.1 : ℝ) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) L)) *
      normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull source wf S full) d ctx.parameters.epsilon theta
        (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
  classical
  intro chart whole inherited
  let unit : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {output | output.2 ∈
        definition73RealAssociatedTimeDomain source.layers ctx.parameters.tau ∧
      ∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L}
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * L) * ENNReal.ofReal (ctx.parameters.tau.1 : ℝ) *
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
    have box := freeReader_mem_originalPositionBox source wf S full ctx lowest alpha
      presentations output member.1.1 member.2.1 member.2.2.1 L hL member.2.2.2.1
    have regular := ActualRawTerminalFreeDescent.freeReader_regularContact
      source wf S d ctx.parameters.epsilon output presentations childPresentations member.1.1
    have graph : (parameterProjection next d theta, freeReader source wf S d output) ∈
        readbackGraph next choices orientations
          (generalCutOutput_free_isFull source wf S full) d ctx.parameters.epsilon
          childPresentations := ⟨regular, member.1.2⟩
    let pair := generalCutJointOutputState source wf S
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S output)
    have recovery := recoverOriginalCutPair_read source wf S d output
    change recoverOriginalCutPair source wf S d pair = output at recovery
    have wholeUnit : recoverOriginalCutPair source wf S d pair ∈ unit := by
      rw [recovery]
      exact ⟨member.2.2.1, member.2.2.2.1⟩
    have clocksCap := recovered_clock_cap_mem_free source wf S full ctx.parameters.tau L
      pair.1 pair.2 wholeUnit
    exact ⟨graph, box, clocksCap⟩
  have kernelBound (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence
          ctx.parameters.epsilon) *
        (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂normalStepKernel deletion full shape d ctx.parameters.epsilon state) ≤
        c * inherited.indicator (fun _ => (1 : ℝ≥0∞)) state := by
    by_cases inside : state ∈ inherited
    · rw [Set.indicator_of_mem inside, mul_one]
      apply le_trans _ (normalStepKernel_original_clock_cap_unit_bound
        deletion full shape hd he ctx.parameters.tau L hL state)
      apply mul_le_mul_right
      apply lintegral_mono
      intro output
      by_cases member : output ∈ whole
      · have bounded : output ∈ unit := ⟨member.2.2.1, member.2.2.2.1⟩
        rw [Set.indicator_of_mem member, Set.indicator_of_mem bounded]
      · rw [Set.indicator_of_notMem member]
        exact bot_le
    · have zero : (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂normalStepKernel deletion full shape d ctx.parameters.epsilon state) = 0 := by
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [ae_normalStepKernel_freeReader deletion full d
          ctx.parameters.epsilon shape state] with output readback
        apply Set.indicator_of_notMem
        intro member
        have retained := pointwise output member
        rw [readback] at retained
        exact inside retained
      rw [zero, Set.indicator_of_notMem inside]
      exact le_of_eq (by simp only [mul_zero])
  change normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d ctx.parameters.epsilon theta
      (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence
        ctx.parameters.epsilon) * ∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂normalStepKernel deletion full shape d ctx.parameters.epsilon obs.2) ≤
    c * normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d ctx.parameters.epsilon theta
      (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2)
  calc
    _ ≤ normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull source wf S full) d ctx.parameters.epsilon theta
        (fun obs => c * inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) :=
      normalizedUnweightedTracePairing_mono next d ctx.parameters.epsilon
        (generalCutOutput_free_isFull source wf S full) choices theta _ _
        (fun obs => kernelBound obs.2)
    _ = _ := normalizedUnweightedTracePairing_const_mul next d ctx.parameters.epsilon c finite
      (generalCutOutput_free_isFull source wf S full) choices theta _

end

end Boltzmann.Estimates.ActualNormalOSectorTrace
