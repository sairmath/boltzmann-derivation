module

public import Boltzmann.Molecule.ActualOneAtomMixedOFixedEvaluation
public import Boltzmann.Molecule.NonfullSignedNullFrontierProfileLimit
public import Boltzmann.Molecule.Definition73UnwindowedTimeDomainBoundary
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Original mixed-fixed O sharp-domain profile pairing


Locked Definition7.3/Remark7.4, printed64--65, Definition8.11(1), printed71,
and Proposition9.1(1), printed75--77. The original fixed labels remain
TOP0/BOTTOM1, and the boundary test reads the entire original fixed tuple.
C1573's actual ALL-fixed/state lower-integral identity gives the genuine
joint compProd law of its explicit mixed-fixed O kernel. The ordinary
profile limit retains every original star variable, fixed label and signed
clock. The original epsilon normalization appears identically on both
sides; no new power or conditional source law is introduced.

The sharp test is the SAME continuous compact base Q cut by the original
strict-time domain. Actual unwindowed endpoint avoidance and the sole-atom
schedule remove its frontier internally. The boundary test phi need only
be continuous: its product with Q is already compact. Source, source-test
product, kernel-product, native pairing and positive-scale ordinary L1 are
derived before the signed integral identity and common-real-scale limit.

Positive dimension and epsilon are precisely the existing profile-limit
scope. Profiles are nonnegative, compactly supported and of unit mass;
no profile continuity is added. The explicit original bottom shape remains
in scope, without discarding empty components. No every-fixed convergence,
ambient-AE trace, physical Delta, arbitrary Borel test or independent
conditional-uniqueness assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedOFixedSharpProfilePairing

open Classical MeasureTheory Filter Set ProbabilityTheory
open NonfullFixedCoordinateTransfer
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

/-- The SAME original sharp-D profile integral converges, against any
continuous ALL-fixed boundary test, to the actual native mixed O output
pairing. Every integrability and source identity used here is derived. -/
theorem measurable_integrable_and_tendsto_sharp_profile_pairing
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (phi : Definition73FixedPhaseConfiguration d M → ℝ) (continuousPhi : Continuous phi)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      definition73RestrictFixedPhase d M state.1
    let source := ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel (d := d)
      schedule hpath presentations one bottom_shape fixed_shape epsilon
    let factor := definition73AssociatedEpsilonFactor d M epsilon
    let output := fun fixed : Definition73FixedPhaseConfiguration d M =>
      factor * ∫ state, sharpQ state ∂source fixed
    let ordinary := (definition73RealAssociatedLebesgueVolume d M).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d M))
    let approximant := fun (scale : ℝ)
        (input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M) =>
      let state := (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)
      (sharpQ state * phi (reader state)) *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale) state).toReal
    Measurable output ∧
      (∀ fixed, Integrable sharpQ (source fixed)) ∧
      Integrable sharpQ (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      Integrable (fun state => sharpQ state * phi (reader state))
        (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      Integrable (fun pair : Definition73FixedPhaseConfiguration d M ×
          Definition73AllEdgeRealAssociatedVariables d M => sharpQ pair.2 * phi pair.1)
        ((volume : Measure (Definition73FixedPhaseConfiguration d M)) ⊗ₘ source) ∧
      Integrable (fun fixed => phi fixed * output fixed)
        (volume : Measure (Definition73FixedPhaseConfiguration d M)) ∧
      (∀ scale : ℝ, 0 < scale → Integrable (approximant scale) ordinary) ∧
      factor * (∫ state, sharpQ state * phi (reader state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫ fixed, phi fixed * output fixed
          ∂(volume : Measure (Definition73FixedPhaseConfiguration d M)) ∧
      Tendsto (fun scale : ℝ => factor * ∫ input, approximant scale input ∂ordinary)
        atTop (𝓝 (∫ fixed, phi fixed * output fixed
          ∂(volume : Measure (Definition73FixedPhaseConfiguration d M)))) := by
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let homeomorph := nonfullFixedCoordinateHomeomorph (d := d) (M := M)
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let source := ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel (d := d)
    schedule hpath presentations one bottom_shape fixed_shape epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
    definition73RestrictFixedPhase d M state.1
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let event : Set X := chart.symm ⁻¹' timeEvent
  let sharpQ := timeEvent.indicator Q
  let factor := definition73AssociatedEpsilonFactor d M epsilon
  let output := fun fixed : Definition73FixedPhaseConfiguration d M =>
    factor * ∫ state, sharpQ state ∂source fixed
  let ordinary := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  have readerContinuous : Continuous reader := by
    change Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      fun edge : Definition73FixedEdge M => state.1 edge.1)
    fun_prop
  have readerMeasurable : Measurable reader := readerContinuous.measurable
  have timeMeasurable : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have eventMeasurable : MeasurableSet event := timeMeasurable.preimage chart.symm.measurable
  have eventNull : nonfullFixedRegularJointMeasure (d := d)
      schedule presentations epsilon (frontier event) = 0 := by
    change mu.map chart (frontier (chart.symm ⁻¹' timeEvent)) = 0
    rw [Measure.map_apply chart.measurable isClosed_frontier.measurableSet]
    change mu (homeomorph ⁻¹' frontier (homeomorph.symm ⁻¹' timeEvent)) = 0
    rw [homeomorph.preimage_frontier]
    have inverseSet : homeomorph ⁻¹' (homeomorph.symm ⁻¹' timeEvent) = timeEvent := by
      ext state
      simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
    rw [inverseSet]
    exact raw_time_frontier_eq_zero schedule hpath presentations one layers tau epsilon
  have sharpMeasurable : Measurable sharpQ := continuousQ.measurable.indicator timeMeasurable
  have outputMeasurable : Measurable output :=
    measurable_const.mul sharpMeasurable.stronglyMeasurable.integral_kernel.measurable
  have fiberL1 (fixed : Definition73FixedPhaseConfiguration d M) :
      Integrable sharpQ (source fixed) :=
    ActualOneAtomMixedOFixedEvaluation.integrable schedule hpath presentations one
      bottom_shape fixed_shape hO epsilon fixed sharpQ sharpMeasurable
  have sharpL1 : Integrable sharpQ mu :=
    (integrable_definition73ScheduledRegularJointMeasure_compact
      schedule hpath presentations epsilon Q continuousQ compactQ).indicator timeMeasurable
  let rawTest := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
    Q state * phi (reader state)
  have rawContinuous : Continuous rawTest :=
    continuousQ.mul (continuousPhi.comp readerContinuous)
  have rawCompact : HasCompactSupport rawTest := compactQ.mul_right
  have rawL1 : Integrable (fun state => sharpQ state * phi (reader state)) mu := by
    have original := (integrable_definition73ScheduledRegularJointMeasure_compact
      schedule hpath presentations epsilon rawTest rawContinuous rawCompact).indicator timeMeasurable
    apply original.congr
    exact Filter.Eventually.of_forall fun state =>
      Set.indicator_mul_left (i := state) timeEvent Q (fun state => phi (reader state))
  let H := fun pair : Definition73FixedPhaseConfiguration d M ×
      Definition73AllEdgeRealAssociatedVariables d M => sharpQ pair.2 * phi pair.1
  have hH : Measurable H :=
    (sharpMeasurable.comp measurable_snd).mul (continuousPhi.measurable.comp measurable_fst)
  have hread : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (reader state, state)) := readerMeasurable.prodMk measurable_id
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel source := by
    letI := (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).isSFiniteKernel_definition73RawAtomStateKernel
      (d := d) epsilon
    dsimp only [source, ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel]
    infer_instance
  have fixedVolume :
      (letI : Fintype (Definition73FixedEdge M) := Fintype.ofFinite _
       (volume : Measure (Definition73FixedPhaseConfiguration d M))) =
        (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
    have same : Fintype.ofFinite (Definition73FixedEdge M) =
        (inferInstance : Fintype (Definition73FixedEdge M)) := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype (Definition73FixedEdge M) =>
      (show Measure (Definition73FixedPhaseConfiguration d M) from
        @volume (Definition73FixedPhaseConfiguration d M)
          (@MeasureSpace.pi (Definition73FixedEdge M) enumeration
            (fun _ => PhasePoint d) (fun _ => inferInstance)))) same
  have law : mu.map (fun state => (reader state, state)) =
      (volume : Measure (Definition73FixedPhaseConfiguration d M)) ⊗ₘ source := by
    apply Measure.ext_of_lintegral _
    intro T hT
    rw [lintegral_map hT hread, Measure.lintegral_compProd hT]
    have original := ActualOneAtomMixedOFixedEvaluation.lintegral_joint_allFixed_test_eq_mixedFixedKernel
      schedule hpath presentations one bottom_shape fixed_shape hO epsilon hT
    rw [fixedVolume] at original
    exact original
  have productL1 : Integrable H
      ((volume : Measure (Definition73FixedPhaseConfiguration d M)) ⊗ₘ source) := by
    rw [← law]
    exact (integrable_map_measure hH.aestronglyMeasurable hread.aemeasurable).mpr rawL1
  have normL1 := (Measure.integrable_compProd_iff productL1.aestronglyMeasurable).mp productL1
  have innerL1 : Integrable (fun fixed => ∫ state, H (fixed, state) ∂source fixed)
      (volume : Measure (Definition73FixedPhaseConfiguration d M)) :=
    normL1.2.mono' hH.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun fixed => norm_integral_le_integral_norm _)
  have innerEq (fixed : Definition73FixedPhaseConfiguration d M) :
      factor * (∫ state, H (fixed, state) ∂source fixed) = phi fixed * output fixed := by
    change factor * (∫ state, sharpQ state * phi fixed ∂source fixed) =
      phi fixed * (factor * ∫ state, sharpQ state ∂source fixed)
    rw [integral_mul_const]
    ring
  have boundaryL1 : Integrable (fun fixed => phi fixed * output fixed)
      (volume : Measure (Definition73FixedPhaseConfiguration d M)) :=
    (innerL1.const_mul factor).congr (Filter.Eventually.of_forall innerEq)
  have pairing : factor * (∫ state, sharpQ state * phi (reader state) ∂mu) =
      ∫ fixed, phi fixed * output fixed
        ∂(volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
    have unscaled : (∫ state, sharpQ state * phi (reader state) ∂mu) =
        ∫ fixed, ∫ state, H (fixed, state) ∂source fixed
          ∂(volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
      calc
        _ = ∫ pair, H pair ∂mu.map (fun state => (reader state, state)) :=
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
      sharpQ (chart.symm input) * phi (reader (chart.symm input)) := by
    by_cases member : chart.symm input ∈ timeEvent
    · have jointMember : input ∈ event := member
      simp only [Set.indicator_of_mem jointMember, sharpQ, Set.indicator_of_mem member,
        jointTest, rawTest]
    · have jointOutside : input ∉ event := member
      simp only [Set.indicator_of_notMem jointOutside, sharpQ,
        Set.indicator_of_notMem member, zero_mul]
  have ordinaryL1 (scale : ℝ) (positiveScale : 0 < scale) :
      Integrable (fun input : X =>
        (sharpQ (chart.symm input) * phi (reader (chart.symm input))) *
          (definition73AllEdgeProfileFluxProduct presentations epsilon
            (definition73ScaledLocalResidualProfiles profiles scale) (chart.symm input)).toReal)
        ordinary := by
    have original := NonfullJointProfileLimit.integrable_scaledProfileFluxProduct_nonfull_joint
      schedule hpath presentations he jointTest jointContinuous jointCompact
      profiles nonnegative unitMass positiveScale
    apply (original.indicator eventMeasurable).congr
    exact Filter.Eventually.of_forall fun input => by
      rw [Set.indicator_mul_left, sameTest]
      rfl
  have target : (∫ input, event.indicator jointTest input
      ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫ state, sharpQ state * phi (reader state) ∂mu := by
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
      ∂ordinary) atTop (𝓝 (∫ input, event.indicator jointTest input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) at convergence
  rw [target] at convergence
  refine ⟨outputMeasurable, fiberL1, sharpL1, rawL1, productL1, boundaryL1, ordinaryL1, pairing, ?_⟩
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

end Boltzmann.Molecule.ActualMixedOFixedSharpProfilePairing
