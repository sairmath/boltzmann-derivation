module

public import Boltzmann.Estimates.ActualFreeSpatialBoxDescent
public import Boltzmann.Molecule.ActualFirstCUnitKernel
public import Boltzmann.Molecule.ActualLastCUnitKernel
public import Boltzmann.Molecule.ActualFirstCExternalClockGain
public import Boltzmann.Molecule.ActualLastCExternalClockGain
public import Boltzmann.Molecule.ActualRecoveredClockCapDescent
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent
public import Boltzmann.Molecule.ActualMixedCommonScalar

/-!
# Actual FIRST/LAST C time gain inside the retained boxed word

Consume the already proved FIRST and LAST own-native two-original-clock
laws on the SAME CGeometry. Preserve the original graph,
current pulled-back boxes, whole signed clocks, all-edge cap and actual
next trace. The original retained free atom supplies the second clock;
no replacement-time or finite-continuation premise is assumed. The exact
2*epsilon^upsilon window replaces the ordinary tau factor. Classification
of a physical good component and other event alternatives remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualCExternalClockBox

open Classical MeasureTheory ProbabilityTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open ActualGeneralFreeFullness ActualNativeKeptFreeReadback
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedNormalAngularPrefix ActualMixedUnweightedTrace
open ActualUnweightedFluxDomination ActualMixedCommonScalar
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualNormalCRecoveredStep ActualRecoveredClockCapDescent
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => (Finset.univ.erase site)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- Eliminate the actual two-original-clock restriction on either genuine
FIRST/LAST collisionKeep block, retaining the same next graph, current
pulled-back boxes and whole free clock/cap test with the exact window gain. -/
theorem collisionKeep_external_clock_box_graph_bound
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (geometry : CGeometry source site) (choices : Choices next)
    (orientations : Orientations next)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (hL : 0 ≤ L)
    (other : (A).incidence.Atom) (upsilon : ℝ)
    (center : source.incidence.Edge → Position d)
    (radius : source.incidence.Edge → ℝ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (theta : Angles next d) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
      {output | (parameterProjection (.collisionKeep wf site kind shape free next) d theta,
          output) ∈ readbackGraph (.collisionKeep wf site kind shape free next)
            (geometry, choices) orientations full d epsilon presentations ∧
        output ∈ edgePositionBox source.incidence center radius ∧
        output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
        |output.2 site - output.2
          (generalCutOutputAtomEquiv source wf S true other).val| ≤ epsilon ^ upsilon ∧
        chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta, state) ∈
          readbackGraph next choices orientations
            (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations ∧
        state ∈ edgePositionBox (A).incidence
          (center ∘ originalFreeEdge source wf S full)
          (radius ∘ originalFreeEdge source wf S full) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
        ∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
    normalizedUnweightedTracePairing (.collisionKeep wf site kind shape free next)
        (geometry, choices) full d epsilon theta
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
      |output.2 site - output.2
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
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S output)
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
          ∂stepKernel source wf site full kind shape geometry d epsilon state) ≤
        c * inherited.indicator (fun _ => (1 : ℝ≥0∞)) state := by
    by_cases inside : state ∈ inherited
    · rw [Set.indicator_of_mem inside, mul_one]
      have localBound : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (B).incidence epsilon) *
          (∫⁻ output, good.indicator (fun _ => (1 : ℝ≥0∞)) output
            ∂stepKernel source wf site full kind shape geometry d epsilon state) ≤ c := by
        cases geometry with
        | inl first =>
            exact ActualFirstCExternalClockGain.stepKernel_original_external_clock_unit_bound
              source wf site full kind shape first.val first.property hd he tau L hL
              other upsilon state
        | inr last =>
            exact ActualLastCExternalClockGain.stepKernel_original_external_clock_unit_bound
              source wf site full kind shape last.val last.property hd he tau L hL
              other upsilon state
      apply le_trans _ localBound
      apply mul_le_mul_right
      apply lintegral_mono
      intro output
      by_cases member : output ∈ whole
      · have bounded : output ∈ good :=
          ⟨member.2.2.1, member.2.2.2.1, member.2.2.2.2.1⟩
        rw [Set.indicator_of_mem member, Set.indicator_of_mem bounded]
      · rw [Set.indicator_of_notMem member]
        exact bot_le
    · let bad : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
        {output | freeReader source wf S d output ≠ state}
      letI : MeasurableEq (Definition73AllEdgeRealAssociatedVariables d (A).incidence) := by
        change MeasurableEq (((A).incidence.Edge → PhasePoint d) ×
          ((A).incidence.Atom → ℝ))
        infer_instance
      have hbad : MeasurableSet bad :=
        (measurableSet_eq_fun (measurable_freeReader source wf S d) measurable_const).compl
      have zero (child : Definition73AllEdgeRealAssociatedVariables d (B).incidence) :
          bad.indicator (fun _ => (1 : ℝ≥0∞))
            (recoverOriginalCutPair source wf S d (state, child)) = 0 := by
        apply Set.indicator_of_notMem
        intro unequal
        exact unequal (freeReader_recover_of_full source wf S d full (state, child))
      have badZero : (∫⁻ output, bad.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂stepKernel source wf site full kind shape geometry d epsilon state) = 0 := by
        unfold stepKernel
        rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair source wf S d)
          state (measurable_const.indicator hbad)]
        have body : Measurable (fun pair :
            Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
              Definition73AllEdgeRealAssociatedVariables d (B).incidence =>
            bad.indicator (fun _ => (1 : ℝ≥0∞))
              (recoverOriginalCutPair source wf S d pair)) :=
          (measurable_const.indicator hbad).comp
            (measurable_recoverOriginalCutPair source wf S d)
        rw [Kernel.lintegral_id_prod body _ state]
        simp_rw [zero]
        exact lintegral_zero
      have integralZero : (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂stepKernel source wf site full kind shape geometry d epsilon state) = 0 := by
        apply le_antisymm (le_trans ?_ badZero.le) bot_le
        apply lintegral_mono
        intro output
        by_cases member : output ∈ whole
        · have wrong : output ∈ bad := by
            intro same
            have retained := pointwise output member
            rw [same] at retained
            exact inside retained
          rw [Set.indicator_of_mem member, Set.indicator_of_mem wrong]
        · rw [Set.indicator_of_notMem member]
          exact bot_le
      rw [integralZero, Set.indicator_of_notMem inside]
      exact le_of_eq (by simp only [mul_zero])
  change normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        ∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂stepKernel source wf site full kind shape geometry d epsilon obs.2) ≤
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

end Boltzmann.Estimates.ActualCExternalClockBox
