module

public import Boltzmann.Molecule.Definition73NonfullSharpDomainProfileLimit
public import Boltzmann.Molecule.Definition73UnwindowedTimeDomainBoundary
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# One-atom sharp-domain profiles paired with the actual fixed-top output


Locked Definition7.3/Remark7.4, printed64--65, and Proposition9.1(2),
Proposition9.2(1), printed75--78. One atom has no parent-time ties under
its genuine schedule. Actual unwindowed endpoint avoidance therefore
removes the entire original strict-D frontier, before restricting to D.
The existing common-profile limit and actual fixed-top disintegration
then identify the SAME signed compact test with its native output pairing.

ALL original fixed labels, star variables and signed clocks remain on
the approximating side. The boundary test reads the literal fixed-top
subtuple; no fixed-bottom label is identified with a top label. No fixed
shape is needed for this joint statement, so the one-fixed-top setting
specializes directly. Source and native-pairing L1 are derived. This is
not every-fixed profile convergence, a weighted-profile theorem, an
arbitrary measurable-input limit or an ambient-AE trace assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneAtomFixedTopSharpProfilePairing

open Classical MeasureTheory Filter Set ProbabilityTheory
open NonfullFixedCoordinateTransfer RetainedFixedTopDisintegration
open scoped Topology ProbabilityTheory

noncomputable section

private theorem nonfull_time_frontier_eq_zero
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1) (layers : LayerData M) (tau : PositiveLayerWidth)
    (epsilon : ℝ) :
    nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
      {input | input.1.2 ∈ frontier (definition73RealAssociatedTimeDomain layers tau)} = 0 := by
  have rawNull : schedule.definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon
      (Prod.snd ⁻¹' frontier (definition73RealAssociatedTimeDomain layers tau)) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards
      [UnwindowedTimeDomainBoundary.ae_scheduledRegularJointMeasure_avoids_atomTimes
        schedule hpath presentations epsilon (definition75AtomLayerLowerTime layers tau),
      UnwindowedTimeDomainBoundary.ae_scheduledRegularJointMeasure_avoids_atomTimes
        schedule hpath presentations epsilon (definition75AtomLayerUpperTime layers tau)]
      with state lower upper
    intro boundary
    have alternatives := UnwindowedTimeDomainBoundary.frontier_realAssociatedTimeDomain_subset
      layers tau boundary
    rcases alternatives with ⟨atom, endpoint | endpoint⟩ |
      ⟨parent, child, relation, _equal⟩
    · exact lower atom endpoint
    · exact upper atom endpoint
    · have order : (schedule.indexOf child).val < (schedule.indexOf parent).val :=
        schedule.indexOf_lt_of_parent relation
      have childBound := (schedule.indexOf child).isLt
      have parentBound := (schedule.indexOf parent).isLt
      omega
  have measurableBoundary : MeasurableSet
      {input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M |
        input.1.2 ∈ frontier (definition73RealAssociatedTimeDomain layers tau)} :=
    isClosed_frontier.measurableSet.preimage (measurable_snd.comp measurable_fst)
  rw [nonfullFixedRegularJointMeasure, Measure.map_apply
    (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).measurable measurableBoundary]
  exact rawNull

/-- The original sharp-D common-profile distribution, tested by the literal
fixed-top reader, is represented by the actual native fixed-top output.
Both signed source-product and native boundary-pairing integrability follow
from compactness and the proved disintegration, without a finite-source premise. -/
theorem measurable_integrable_and_tendsto_sharp_profile_pairing
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1) (layers : LayerData M) (tau : PositiveLayerWidth)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (phi : FixedTopPhase d M → ℝ) (continuousPhi : Continuous phi)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let factor := definition73AssociatedEpsilonFactor d M epsilon
    let output := fun fixed : FixedTopPhase d M => factor *
      ∫ state, sharpQ state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed
    Measurable output ∧
      Integrable (fun state => sharpQ state * phi (fixedTopReader state))
        (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      Integrable (fun fixed => phi fixed * output fixed)
        (volume : Measure (FixedTopPhase d M)) ∧
      factor * (∫ state, sharpQ state * phi (fixedTopReader state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫ fixed, phi fixed * output fixed ∂(volume : Measure (FixedTopPhase d M)) ∧
      Tendsto (fun scale : ℝ => factor *
        ∫ input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M,
          let state := (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)
          (sharpQ state * phi (fixedTopReader state)) *
            (definition73AllEdgeProfileFluxProduct presentations epsilon
              (definition73ScaledLocalResidualProfiles profiles scale) state).toReal
          ∂((definition73RealAssociatedLebesgueVolume d M).prod
            (volume : Measure (Definition73FixedPhaseConfiguration d M))))
        atTop (𝓝 (∫ fixed, phi fixed * output fixed
          ∂(volume : Measure (FixedTopPhase d M)))) := by
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let event : Set X := {input | input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := timeEvent.indicator Q
  let factor := definition73AssociatedEpsilonFactor d M epsilon
  let output := fun fixed : FixedTopPhase d M => factor * ∫ state, sharpQ state ∂source fixed
  have readerContinuous : Continuous (fixedTopReader (d := d) (M := M)) := by
    change Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      fun edge : FixedTopEdge M => state.1 edge.1.1)
    fun_prop
  have timeMeasurable : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have sharpMeasurable : Measurable sharpQ := continuousQ.measurable.indicator timeMeasurable
  have outputMeasurable : Measurable output :=
    measurable_const.mul sharpMeasurable.stronglyMeasurable.integral_kernel.measurable
  let rawTest := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
    Q state * phi (fixedTopReader state)
  have rawContinuous : Continuous rawTest :=
    continuousQ.mul (continuousPhi.comp readerContinuous)
  have rawCompact : HasCompactSupport rawTest := compactQ.mul_right
  have rawL1 : Integrable (fun state => sharpQ state * phi (fixedTopReader state)) mu := by
    have original := (integrable_definition73ScheduledRegularJointMeasure_compact
      schedule hpath presentations epsilon rawTest rawContinuous rawCompact).indicator timeMeasurable
    apply original.congr
    exact Filter.Eventually.of_forall fun state =>
      Set.indicator_mul_left (i := state) timeEvent Q (fun state => phi (fixedTopReader state))
  let H := fun pair : FixedTopPhase d M × Definition73AllEdgeRealAssociatedVariables d M =>
    sharpQ pair.2 * phi pair.1
  have hH : Measurable H :=
    (sharpMeasurable.comp measurable_snd).mul (continuousPhi.measurable.comp measurable_fst)
  have hread : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (fixedTopReader state, state)) := measurable_fixedTopReader.prodMk measurable_id
  have law := joint_map_retainedFixedTop_eq_compProd schedule hpath presentations hd he
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (FixedTopPhase d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel source := isSFiniteKernel_retainedFixedTopKernel
    schedule hpath presentations epsilon
  have productL1 : Integrable H ((volume : Measure (FixedTopPhase d M)) ⊗ₘ source) := by
    rw [← law]
    exact (integrable_map_measure hH.aestronglyMeasurable hread.aemeasurable).mpr rawL1
  have normL1 := (Measure.integrable_compProd_iff productL1.aestronglyMeasurable).mp productL1
  have innerL1 : Integrable (fun fixed => ∫ state, H (fixed, state) ∂source fixed)
      (volume : Measure (FixedTopPhase d M)) :=
    normL1.2.mono' hH.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun fixed => norm_integral_le_integral_norm _)
  have innerEq (fixed : FixedTopPhase d M) :
      factor * (∫ state, H (fixed, state) ∂source fixed) = phi fixed * output fixed := by
    change factor * (∫ state, sharpQ state * phi fixed ∂source fixed) =
      phi fixed * (factor * ∫ state, sharpQ state ∂source fixed)
    rw [integral_mul_const]
    ring
  have boundaryL1 : Integrable (fun fixed => phi fixed * output fixed)
      (volume : Measure (FixedTopPhase d M)) :=
    (innerL1.const_mul factor).congr (Filter.Eventually.of_forall innerEq)
  have pairing : factor * (∫ state, sharpQ state * phi (fixedTopReader state) ∂mu) =
      ∫ fixed, phi fixed * output fixed ∂(volume : Measure (FixedTopPhase d M)) := by
    have unscaled : (∫ state, sharpQ state * phi (fixedTopReader state) ∂mu) =
        ∫ fixed, ∫ state, H (fixed, state) ∂source fixed
          ∂(volume : Measure (FixedTopPhase d M)) := by
      calc
        _ = ∫ pair, H pair ∂mu.map (fun state => (fixedTopReader state, state)) :=
          (integral_map hread.aemeasurable hH.aestronglyMeasurable).symm
        _ = _ := by
          rw [law]
          exact Measure.integral_compProd productL1
    rw [unscaled, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall innerEq)
  let jointTest : X → ℝ := fun input => rawTest (chart.symm input)
  have jointContinuous : Continuous jointTest :=
    rawContinuous.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm
  have jointCompact : HasCompactSupport jointTest :=
    rawCompact.comp_homeomorph (nonfullFixedCoordinateHomeomorph (d := d) (M := M)).symm
  have sameTest (input : X) : event.indicator jointTest input =
      sharpQ (chart.symm input) * phi (fixedTopReader (chart.symm input)) := by
    by_cases member : input ∈ event
    · have rawMember : chart.symm input ∈ timeEvent := member
      simp only [Set.indicator_of_mem member, sharpQ, Set.indicator_of_mem rawMember,
        jointTest, rawTest]
    · have rawOutside : chart.symm input ∉ timeEvent := member
      simp only [Set.indicator_of_notMem member, sharpQ,
        Set.indicator_of_notMem rawOutside, zero_mul]
  have target : (∫ input, event.indicator jointTest input
      ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫ state, sharpQ state * phi (fixedTopReader state) ∂mu := by
    rw [nonfullFixedRegularJointMeasure, integral_map_equiv]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun state => by
      dsimp only
      rw [sameTest, chart.symm_apply_apply]
  have convergence := NonfullSharpDomainProfileLimit.tendsto_compact_sharp_domain_of_boundary_null
    schedule hpath presentations layers tau hd he
    (nonfull_time_frontier_eq_zero schedule hpath presentations one layers tau epsilon)
    jointTest jointContinuous jointCompact profiles nonnegative compactProfiles unitMass
  change Tendsto (fun scale : ℝ =>
    ∫ input, event.indicator jointTest input *
      (definition73AllEdgeProfileFluxProduct presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale) (chart.symm input)).toReal
      ∂((definition73RealAssociatedLebesgueVolume d M).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M))))
    atTop (𝓝 (∫ input, event.indicator jointTest input
      ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) at convergence
  rw [target] at convergence
  refine ⟨outputMeasurable, rawL1, boundaryL1, pairing, ?_⟩
  have scaled := convergence.const_mul factor
  rw [pairing] at scaled
  apply scaled.congr'
  apply Filter.Eventually.of_forall
  intro scale
  dsimp only
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun input =>
    congrArg (fun value : ℝ => value *
      (definition73AllEdgeProfileFluxProduct presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale) (chart.symm input)).toReal)
      (sameTest input)

end

end Boltzmann.Molecule.ActualOneAtomFixedTopSharpProfilePairing
