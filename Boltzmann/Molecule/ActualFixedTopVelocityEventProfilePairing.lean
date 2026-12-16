module

public import Boltzmann.Molecule.ActualFixedTopWeakVelocityFrontier
public import Boltzmann.Molecule.NonfullSignedNullFrontierProfileLimit
public import Boltzmann.Molecule.Definition73UnwindowedTimeDomainBoundary
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Literal fixed-top velocity-event and complementary sharp-profile pairings


Locked Definition7.3/Remark7.4, printed64--65, Proposition8.18, printed74,
and Proposition9.2(1)/(9.14), printed77--78. The SAME continuous compact
raw test is restricted first to the original strict time domain and then
to either the original close-velocity event or its complement. The
actual one-C fixed-top frontier theorem supplies velocity-boundary
nullity internally; actual endpoint avoidance supplies time-boundary
nullity. The exact nonfull homeomorphism retains every original fixed
label, star variable and signed clock on the approximating side.

The common real-scale signed profile limit is paired with the EXISTING
retained-fixed-top kernel through its proved joint compProd law. The
boundary test need only be continuous: compactness of the raw test
already makes its product compact. Selected source L1, source-product
L1, native pairing L1 and global output measurability are derived.
This is not every-fixed profile convergence, a selected-own-norm bound,
an arbitrary Borel trace theorem, or the full physical operation identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopVelocityEventProfilePairing

open Classical MeasureTheory Filter Set ProbabilityTheory
open NonfullFixedCoordinateTransfer RetainedFixedTopDisintegration
open scoped Topology ProbabilityTheory

noncomputable section

private theorem raw_time_frontier_eq_zero
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1) (layers : LayerData M) (tau : PositiveLayerWidth)
    (epsilon : ℝ) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      (frontier {state : Definition73AllEdgeRealAssociatedVariables d M |
        state.2 ∈ definition73RealAssociatedTimeDomain layers tau}) = 0 := by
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
  exact measure_mono_null
    (continuous_snd.frontier_preimage_subset
      (definition73RealAssociatedTimeDomain layers tau)) rawNull

/-- Both literal velocity branches of the SAME sharp-D input have the
original common-profile pairing with their actual native fixed-top output.
`keepEvent = true` selects the close-pair event; false selects its exact
complement. No frontier-nullity, source-L1 or source-law premise is assumed. -/
theorem measurable_integrable_and_tendsto_velocity_event_profile_pairing
    {M : RawIncidence} {d : ℕ}
    (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (hC : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) {r : ℝ} (hr : 0 < r)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (phi : FixedTopPhase d M → ℝ) (continuousPhi : Continuous phi)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    let atom := schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)
    let velocityEvent := OriginalWeakVelocityEvent.event (d := d) atom r
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    ∀ keepEvent : Bool,
    let branch := if keepEvent = true then velocityEvent else velocityEventᶜ
    let selected := branch.indicator sharpQ
    let factor := definition73AssociatedEpsilonFactor d M epsilon
    let output := fun fixed : FixedTopPhase d M => factor *
      ∫ state, selected state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed
    Measurable output ∧
      Integrable selected
        (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      Integrable (fun state => selected state * phi (fixedTopReader state))
        (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      Integrable (fun fixed => phi fixed * output fixed)
        (volume : Measure (FixedTopPhase d M)) ∧
      factor * (∫ state, selected state * phi (fixedTopReader state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫ fixed, phi fixed * output fixed ∂(volume : Measure (FixedTopPhase d M)) ∧
      Tendsto (fun scale : ℝ => factor *
        ∫ input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M,
          let state := (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)
          (selected state * phi (fixedTopReader state)) *
            (definition73AllEdgeProfileFluxProduct presentations epsilon
              (definition73ScaledLocalResidualProfiles profiles scale) state).toReal
          ∂((definition73RealAssociatedLebesgueVolume d M).prod
            (volume : Measure (Definition73FixedPhaseConfiguration d M))))
        atTop (𝓝 (∫ fixed, phi fixed * output fixed
          ∂(volume : Measure (FixedTopPhase d M)))) := by
  dsimp only
  intro keepEvent
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let homeomorph := nonfullFixedCoordinateHomeomorph (d := d) (M := M)
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  let atom := schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)
  let velocityEvent := OriginalWeakVelocityEvent.event (d := d) atom r
  let branch := if keepEvent = true then velocityEvent else velocityEventᶜ
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let combined := timeEvent ∩ branch
  let event : Set X := chart.symm ⁻¹' combined
  let sharpQ := timeEvent.indicator Q
  let selected := branch.indicator sharpQ
  let factor := definition73AssociatedEpsilonFactor d M epsilon
  let output := fun fixed : FixedTopPhase d M => factor * ∫ state, selected state ∂source fixed
  have velocityMeasurable : MeasurableSet velocityEvent :=
    OriginalWeakVelocityEvent.measurableSet_event atom r
  have velocityNull : mu (frontier velocityEvent) = 0 :=
    ActualFixedTopWeakVelocityFrontier.scheduledRegularJoint_frontier_event_eq_zero
      hd schedule hpath presentations one top_shape fixed_shape hC he hr
  have branchMeasurable : MeasurableSet branch := by
    by_cases choice : keepEvent = true
    · simpa only [branch, ite_eq_left choice] using velocityMeasurable
    · simpa only [branch, ite_eq_right choice] using velocityMeasurable.compl
  have branchNull : mu (frontier branch) = 0 := by
    by_cases choice : keepEvent = true
    · simpa only [branch, ite_eq_left choice] using velocityNull
    · simpa only [branch, ite_eq_right choice, frontier_compl] using velocityNull
  have timeMeasurable : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have timeNull : mu (frontier timeEvent) = 0 :=
    raw_time_frontier_eq_zero schedule hpath presentations one layers tau epsilon
  have combinedMeasurable : MeasurableSet combined := timeMeasurable.inter branchMeasurable
  have combinedSubset : frontier combined ⊆ frontier timeEvent ∪ frontier branch := by
    intro state member
    rcases frontier_inter_subset timeEvent branch member with first | second
    · exact Or.inl first.1
    · exact Or.inr second.2
  have combinedNull : mu (frontier combined) = 0 :=
    measure_mono_null combinedSubset (measure_union_null_iff.mpr ⟨timeNull, branchNull⟩)
  have eventMeasurable : MeasurableSet event :=
    combinedMeasurable.preimage chart.symm.measurable
  have eventNull : nonfullFixedRegularJointMeasure (d := d)
      schedule presentations epsilon (frontier event) = 0 := by
    change mu.map chart (frontier (chart.symm ⁻¹' combined)) = 0
    rw [Measure.map_apply chart.measurable isClosed_frontier.measurableSet]
    change mu (homeomorph ⁻¹' frontier (homeomorph.symm ⁻¹' combined)) = 0
    rw [homeomorph.preimage_frontier]
    have inverseSet : homeomorph ⁻¹' (homeomorph.symm ⁻¹' combined) = combined := by
      ext state
      simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
    rw [inverseSet]
    exact combinedNull
  have selectedEq : selected = combined.indicator Q := by
    funext state
    by_cases inTime : state ∈ timeEvent <;> by_cases inBranch : state ∈ branch <;>
      simp [selected, sharpQ, combined, inTime, inBranch]
  have selectedMeasurable : Measurable selected :=
    (continuousQ.measurable.indicator timeMeasurable).indicator branchMeasurable
  have outputMeasurable : Measurable output :=
    measurable_const.mul selectedMeasurable.stronglyMeasurable.integral_kernel.measurable
  have selectedL1 : Integrable selected mu := by
    rw [selectedEq]
    exact (integrable_definition73ScheduledRegularJointMeasure_compact
      schedule hpath presentations epsilon Q continuousQ compactQ).indicator combinedMeasurable
  have readerContinuous : Continuous (fixedTopReader (d := d) (M := M)) := by
    change Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      fun edge : FixedTopEdge M => state.1 edge.1.1)
    fun_prop
  let rawTest := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
    Q state * phi (fixedTopReader state)
  have rawContinuous : Continuous rawTest :=
    continuousQ.mul (continuousPhi.comp readerContinuous)
  have rawCompact : HasCompactSupport rawTest := compactQ.mul_right
  have rawL1 : Integrable (fun state => selected state * phi (fixedTopReader state)) mu := by
    have original := (integrable_definition73ScheduledRegularJointMeasure_compact
      schedule hpath presentations epsilon rawTest rawContinuous rawCompact).indicator
        combinedMeasurable
    apply original.congr
    exact Filter.Eventually.of_forall fun state => by
      rw [selectedEq]
      exact Set.indicator_mul_left (i := state) combined Q
        (fun state => phi (fixedTopReader state))
  let H := fun pair : FixedTopPhase d M × Definition73AllEdgeRealAssociatedVariables d M =>
    selected pair.2 * phi pair.1
  have hH : Measurable H :=
    (selectedMeasurable.comp measurable_snd).mul (continuousPhi.measurable.comp measurable_fst)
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
    change factor * (∫ state, selected state * phi fixed ∂source fixed) =
      phi fixed * (factor * ∫ state, selected state ∂source fixed)
    rw [integral_mul_const]
    ring
  have boundaryL1 : Integrable (fun fixed => phi fixed * output fixed)
      (volume : Measure (FixedTopPhase d M)) :=
    (innerL1.const_mul factor).congr (Filter.Eventually.of_forall innerEq)
  have pairing : factor * (∫ state, selected state * phi (fixedTopReader state) ∂mu) =
      ∫ fixed, phi fixed * output fixed ∂(volume : Measure (FixedTopPhase d M)) := by
    have unscaled : (∫ state, selected state * phi (fixedTopReader state) ∂mu) =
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
      selected (chart.symm input) * phi (fixedTopReader (chart.symm input)) := by
    rw [selectedEq]
    by_cases member : chart.symm input ∈ combined
    · have jointMember : input ∈ event := member
      simp only [Set.indicator_of_mem jointMember, Set.indicator_of_mem member,
        jointTest, rawTest]
    · have jointOutside : input ∉ event := member
      simp only [Set.indicator_of_notMem jointOutside, Set.indicator_of_notMem member, zero_mul]
  have target : (∫ input, event.indicator jointTest input
      ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫ state, selected state * phi (fixedTopReader state) ∂mu := by
    rw [nonfullFixedRegularJointMeasure, integral_map_equiv]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun state => by
      dsimp only
      rw [sameTest, chart.symm_apply_apply]
  have convergence := NonfullSignedNullFrontierProfileLimit.tendsto_compact_indicator_of_null_frontier
    schedule hpath presentations hd he event eventMeasurable eventNull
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
  refine ⟨outputMeasurable, selectedL1, rawL1, boundaryL1, pairing, ?_⟩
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

end Boltzmann.Molecule.ActualFixedTopVelocityEventProfilePairing
