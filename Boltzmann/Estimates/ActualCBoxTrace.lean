module

public import Boltzmann.Estimates.ActualFreeSpatialBoxDescent
public import Boltzmann.Molecule.ActualFirstCUnitKernel
public import Boltzmann.Molecule.ActualLastCUnitKernel
public import Boltzmann.Molecule.ActualRecoveredClockCapDescent
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent
public import Boltzmann.Molecule.ActualMixedCommonScalar

/-!
# One actual FIRST/LAST C step retains the pullback of CURRENT spatial boxes

The actual current-box descent is used by this genuine kept-C step.
This local inequality alone does not assert finite remaining-word mass.

The current actual graph, edgewise box, whole strict clock/cap test and
arbitrary original full-real event stay on the left. The actual free reader
supplies the SAME next graph and exactly the current center/radius fields
composed with originalFreeEdge, with no new bottom sector or recentering.
The genuine C map/id-product kernel retains this free state. A measurable
bad-reader indicator has zero integral outside the inherited constraints,
without assuming the arbitrary event measurable. Inside, the actual FIRST
or LAST local clock/cap unit bound applies to the SAME CGeometry.

Only the exact local scalar is proved finite. The next native trace may be
infinite; no child event equality or sharp whole-word estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualCBoxTrace

open Classical MeasureTheory ProbabilityTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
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

/-- Eliminate one genuine FIRST/LAST collisionKeep block while keeping the
next graph, exact pullback of CURRENT edge boxes and whole free clock/cap
test. The arbitrary original event is enlarged, not made a child event. -/
theorem collisionKeep_box_graph_bound
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (geometry : CGeometry source site) (choices : Choices next)
    (orientations : Orientations next)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (hL : 0 ≤ L)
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
    normalizedUnweightedTracePairing (.collisionKeep wf site kind shape free next)
        (geometry, choices) full d epsilon theta
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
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
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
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
          (∫⁻ output, unit.indicator (fun _ => (1 : ℝ≥0∞)) output
            ∂stepKernel source wf site full kind shape geometry d epsilon state) ≤ c := by
        cases geometry with
        | inl first =>
            exact ActualFirstCUnitKernel.stepKernel_original_clock_cap_unit_bound
              source wf site full kind shape first.val first.property hd he tau L hL state
        | inr last =>
            exact ActualLastCUnitKernel.stepKernel_original_clock_cap_unit_bound
              source wf site full kind shape last.val last.property hd he tau L hL state
      apply le_trans _ localBound
      apply mul_le_mul_right
      apply lintegral_mono
      intro output
      by_cases member : output ∈ whole
      · have bounded : output ∈ unit := ⟨member.2.2.1, member.2.2.2.1⟩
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

end Boltzmann.Estimates.ActualCBoxTrace
