module

public import Boltzmann.Molecule.ActualFixedTopPositionPairBoundary
public import Boltzmann.Molecule.NonfullSignedNullFrontierProfileLimit
public import Boltzmann.Molecule.Definition73UnwindowedTimeDomainBoundary
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Original pair-position weighted sharp-profile pairing


Locked Definition7.3/Remark7.4, printed64--65, and Proposition9.2,
printed75--78. For two ORIGINAL incident edge readers, retain weight one on the closed
near pair event and epsilon^upsilon outside: a + (1-a) * 1_near. From
0 < epsilon < 1 and 0 < upsilon, the radius epsilon^(1-upsilon) is strictly
larger than abs epsilon. The actual fixed-TOP0 pair-position frontier
therefore has zero scheduled-joint mass by the affine-time theorem, with
no velocity exceptional-set or extra nullity premise. Actual signed-time
endpoint avoidance supplies the separate strict-D frontier.

The SAME continuous compact original Q is cut by strict D. Its weighted
common-real-profile pairing converges to the actual retained-fixed-TOP
output paired against a merely continuous boundary test. Ordinary
positive-scale L1, original source L1, source-product L1, compProd L1 and
native boundary-pairing L1 are derived before integral addition.
All original fixed labels and signed clocks remain on the profile side.
The one-atom, original top shape and fixed-TOP0 shape are explicit; both
C and O, including equal original edges, are allowed. No legal-pair,
fullness, upper-upsilon, gain threshold or source-L1 premise is added.
This is not every-fixed profile convergence, a weighted analytic gain,
an arbitrary Borel trace, or a full physical-operation identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopPairWeightedProfilePairing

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

/-- The literal original-pair closed-near weight has the SAME sharp-D
common-profile pairing with the actual native retained-TOP output.
Source and ordinary-profile integrability are derived, as is frontier
nullity; the original edges and positive upsilon precede Q. -/
theorem measurable_integrable_and_tendsto_pair_weighted_profile_pairing
    {M : RawIncidence} {d : ℕ}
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
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon < 1)
    (edge edge' : M.Edge)
    (incident : edge ∈ M.edgesAtAtom (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)))
    (incident' : edge' ∈ M.edgesAtAtom (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (phi : FixedTopPhase d M → ℝ) (continuousPhi : Continuous phi)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    let near := {state : Definition73AllEdgeRealAssociatedVariables d M |
      ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)}
    let W := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      epsilon ^ upsilon + (1 - epsilon ^ upsilon) *
        near.indicator (fun _ => (1 : ℝ)) state
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let selected := fun state => W state * sharpQ state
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
      (∀ scale : ℝ, 0 < scale →
        Integrable (fun input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M =>
          let state := (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)
          (selected state * phi (fixedTopReader state)) *
            (definition73AllEdgeProfileFluxProduct presentations epsilon
              (definition73ScaledLocalResidualProfiles profiles scale) state).toReal)
          ((definition73RealAssociatedLebesgueVolume d M).prod
            (volume : Measure (Definition73FixedPhaseConfiguration d M)))) ∧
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
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let homeomorph := nonfullFixedCoordinateHomeomorph (d := d) (M := M)
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  let jointSource := nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
  let ordinary := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  let near := {state : Definition73AllEdgeRealAssociatedVariables d M |
    ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)}
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let combined := timeEvent ∩ near
  let a := epsilon ^ upsilon
  let W := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
    a + (1 - a) * near.indicator (fun _ => (1 : ℝ)) state
  let sharpQ := timeEvent.indicator Q
  let selected := fun state => W state * sharpQ state
  let factor := definition73AssociatedEpsilonFactor d M epsilon
  let output := fun fixed : FixedTopPhase d M => factor * ∫ state, selected state ∂source fixed
  have nearContinuous : Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      ‖(state.1 edge).1 - (state.1 edge').1‖) := by fun_prop
  have nearMeasurable : MeasurableSet near :=
    (isClosed_le nearContinuous continuous_const).measurableSet
  have radiusLarge : |epsilon| < epsilon ^ (1 - upsilon) := by
    rw [abs_of_pos he]
    exact Real.self_lt_rpow_of_lt_one he heOne (by linarith)
  have nearNull : mu (frontier near) = 0 :=
    ActualFixedTopPositionPairBoundary.scheduledRegularJoint_frontier_position_near_eq_zero
      hd schedule hpath presentations one top_shape fixed_shape he radiusLarge
      edge edge' incident incident'
  have timeMeasurable : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have timeNull : mu (frontier timeEvent) = 0 :=
    raw_time_frontier_eq_zero schedule hpath presentations one layers tau epsilon
  have combinedMeasurable : MeasurableSet combined := timeMeasurable.inter nearMeasurable
  have combinedSubset : frontier combined ⊆ frontier timeEvent ∪ frontier near := by
    intro state member
    rcases frontier_inter_subset timeEvent near member with first | second
    · exact Or.inl first.1
    · exact Or.inr second.2
  have combinedNull : mu (frontier combined) = 0 :=
    measure_mono_null combinedSubset (measure_union_null_iff.mpr ⟨timeNull, nearNull⟩)
  have pullNull (s : Set (Definition73AllEdgeRealAssociatedVariables d M))
      (hs : mu (frontier s) = 0) :
      jointSource (frontier (chart.symm ⁻¹' s)) = 0 := by
    change mu.map chart (frontier (chart.symm ⁻¹' s)) = 0
    rw [Measure.map_apply chart.measurable isClosed_frontier.measurableSet]
    change mu (homeomorph ⁻¹' frontier (homeomorph.symm ⁻¹' s)) = 0
    rw [homeomorph.preimage_frontier]
    have inverseSet : homeomorph ⁻¹' (homeomorph.symm ⁻¹' s) = s := by
      ext state
      simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
    rw [inverseSet]
    exact hs
  have intersectionEq (f : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
      (state : Definition73AllEdgeRealAssociatedVariables d M) :
      combined.indicator f state =
        near.indicator (fun _ => (1 : ℝ)) state * timeEvent.indicator f state := by
    by_cases inNear : state ∈ near <;> by_cases inTime : state ∈ timeEvent <;>
      simp [combined, inNear, inTime]
  have weightedSplit (f : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
      (state : Definition73AllEdgeRealAssociatedVariables d M) :
      W state * timeEvent.indicator f state =
        a * timeEvent.indicator f state + (1 - a) * combined.indicator f state := by
    rw [intersectionEq]
    dsimp only [W]
    ring
  have weightedL1 (f : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
      (continuousF : Continuous f) (compactF : HasCompactSupport f) :
      Integrable (fun state => W state * timeEvent.indicator f state) mu := by
    have original := integrable_definition73ScheduledRegularJointMeasure_compact
      schedule hpath presentations epsilon f continuousF compactF
    have pieces := ((original.indicator timeMeasurable).const_mul a).add
      ((original.indicator combinedMeasurable).const_mul (1 - a))
    exact pieces.congr (Filter.Eventually.of_forall fun state => (weightedSplit f state).symm)
  have wMeasurable : Measurable W :=
    measurable_const.add
      (measurable_const.mul (measurable_const.indicator nearMeasurable))
  have selectedMeasurable : Measurable selected :=
    wMeasurable.mul (continuousQ.measurable.indicator timeMeasurable)
  have outputMeasurable : Measurable output :=
    measurable_const.mul selectedMeasurable.stronglyMeasurable.integral_kernel.measurable
  have selectedL1 : Integrable selected mu := weightedL1 Q continuousQ compactQ
  have readerContinuous : Continuous (fixedTopReader (d := d) (M := M)) := by
    change Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      fun fixedEdge : FixedTopEdge M => state.1 fixedEdge.1.1)
    fun_prop
  let rawTest := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
    Q state * phi (fixedTopReader state)
  have rawContinuous : Continuous rawTest :=
    continuousQ.mul (continuousPhi.comp readerContinuous)
  have rawCompact : HasCompactSupport rawTest := compactQ.mul_right
  have rawProductEq (state : Definition73AllEdgeRealAssociatedVariables d M) :
      W state * timeEvent.indicator rawTest state =
        selected state * phi (fixedTopReader state) := by
    calc
      _ = W state * (timeEvent.indicator Q state * phi (fixedTopReader state)) :=
        congrArg (fun value : ℝ => W state * value)
          (Set.indicator_mul_left (i := state) timeEvent Q
            (fun state => phi (fixedTopReader state)))
      _ = _ := (mul_assoc _ _ _).symm
  have rawL1 : Integrable (fun state => selected state * phi (fixedTopReader state)) mu :=
    (weightedL1 rawTest rawContinuous rawCompact).congr
      (Filter.Eventually.of_forall rawProductEq)
  let jointTest : X → ℝ := fun input => rawTest (chart.symm input)
  have jointContinuous : Continuous jointTest :=
    rawContinuous.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm
  have jointCompact : HasCompactSupport jointTest :=
    rawCompact.comp_homeomorph (nonfullFixedCoordinateHomeomorph (d := d) (M := M)).symm
  let timeJoint : Set X := chart.symm ⁻¹' timeEvent
  let nearJoint : Set X := chart.symm ⁻¹' combined
  let f0 : X → ℝ := timeJoint.indicator jointTest
  let f1 : X → ℝ := nearJoint.indicator jointTest
  let jointWeighted : X → ℝ := fun input => a * f0 input + (1 - a) * f1 input
  let weight : ℝ → X → ℝ := fun scale input =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles profiles scale) (chart.symm input)).toReal
  have timeJointMeasurable : MeasurableSet timeJoint :=
    timeMeasurable.preimage chart.symm.measurable
  have nearJointMeasurable : MeasurableSet nearJoint :=
    combinedMeasurable.preimage chart.symm.measurable
  have indicatorPull (s : Set (Definition73AllEdgeRealAssociatedVariables d M)) (input : X) :
      (chart.symm ⁻¹' s).indicator jointTest input = s.indicator rawTest (chart.symm input) := by
    by_cases member : chart.symm input ∈ s <;>
      simp [Set.indicator, Set.mem_preimage, member, jointTest]
  have sameTest (input : X) : jointWeighted input =
      selected (chart.symm input) * phi (fixedTopReader (chart.symm input)) := by
    calc
      _ = a * timeEvent.indicator rawTest (chart.symm input) +
          (1 - a) * combined.indicator rawTest (chart.symm input) := by
        dsimp only [jointWeighted, f0, f1, timeJoint, nearJoint]
        rw [indicatorPull, indicatorPull]
      _ = W (chart.symm input) * timeEvent.indicator rawTest (chart.symm input) :=
        (weightedSplit rawTest (chart.symm input)).symm
      _ = _ := rawProductEq (chart.symm input)
  have compactJointL1 : Integrable jointTest jointSource :=
    integrable_nonfullFixedRegularJointMeasure_compact
      schedule hpath presentations epsilon jointTest jointContinuous jointCompact
  have sourceL0 : Integrable f0 jointSource := compactJointL1.indicator timeJointMeasurable
  have sourceL1 : Integrable f1 jointSource := compactJointL1.indicator nearJointMeasurable
  have ordinaryL1 (s : Set X) (hs : MeasurableSet s)
      {scale : ℝ} (positiveScale : 0 < scale) :
      Integrable (fun input => s.indicator jointTest input * weight scale input) ordinary := by
    have original := NonfullJointProfileLimit.integrable_scaledProfileFluxProduct_nonfull_joint
      schedule hpath presentations he jointTest jointContinuous jointCompact
      profiles nonnegative unitMass positiveScale
    change Integrable (fun input => jointTest input * weight scale input) ordinary at original
    apply (original.indicator hs).congr
    exact Filter.Eventually.of_forall fun input => by
      by_cases member : input ∈ s <;> simp [Set.indicator, member, weight]
  have profileL1 (scale : ℝ) (positiveScale : 0 < scale) :
      Integrable (fun input => jointWeighted input * weight scale input) ordinary := by
    have pieces := ((ordinaryL1 timeJoint timeJointMeasurable positiveScale).const_mul a).add
      ((ordinaryL1 nearJoint nearJointMeasurable positiveScale).const_mul (1 - a))
    apply pieces.congr
    exact Filter.Eventually.of_forall fun input => by
      change a * (f0 input * weight scale input) + (1 - a) * (f1 input * weight scale input) =
        jointWeighted input * weight scale input
      dsimp only [jointWeighted]
      ring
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
  have sourceIntegral :
      a * (∫ input, f0 input ∂jointSource) + (1 - a) * (∫ input, f1 input ∂jointSource) =
        ∫ input, jointWeighted input ∂jointSource := by
    dsimp only [jointWeighted]
    rw [integral_add (sourceL0.const_mul a) (sourceL1.const_mul (1 - a)),
      integral_const_mul, integral_const_mul]
  have target : (∫ input, jointWeighted input ∂jointSource) =
      ∫ state, selected state * phi (fixedTopReader state) ∂mu := by
    change (∫ input, jointWeighted input
      ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) = _
    rw [nonfullFixedRegularJointMeasure, integral_map_equiv]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun state => by
      dsimp only
      rw [sameTest, chart.symm_apply_apply]
  have limit0 := NonfullSignedNullFrontierProfileLimit.tendsto_compact_indicator_of_null_frontier
    schedule hpath presentations hd he timeJoint timeJointMeasurable (pullNull timeEvent timeNull)
    jointTest jointContinuous jointCompact profiles nonnegative compactProfiles unitMass
  have limit1 := NonfullSignedNullFrontierProfileLimit.tendsto_compact_indicator_of_null_frontier
    schedule hpath presentations hd he nearJoint nearJointMeasurable (pullNull combined combinedNull)
    jointTest jointContinuous jointCompact profiles nonnegative compactProfiles unitMass
  have sumLimit := (limit0.const_mul a).add (limit1.const_mul (1 - a))
  change Tendsto (fun scale : ℝ =>
    a * (∫ input, f0 input * weight scale input ∂ordinary) +
    (1 - a) * (∫ input, f1 input * weight scale input ∂ordinary))
    atTop (𝓝 (a * (∫ input, f0 input ∂jointSource) +
      (1 - a) * (∫ input, f1 input ∂jointSource))) at sumLimit
  rw [sourceIntegral] at sumLimit
  have weightedLimit : Tendsto (fun scale : ℝ =>
      ∫ input, jointWeighted input * weight scale input ∂ordinary)
      atTop (𝓝 (∫ input, jointWeighted input ∂jointSource)) := by
    apply sumLimit.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
    calc
      _ = ∫ input, a * (f0 input * weight scale input) +
          (1 - a) * (f1 input * weight scale input) ∂ordinary := by
        rw [integral_add
          ((ordinaryL1 timeJoint timeJointMeasurable positiveScale).const_mul a)
          ((ordinaryL1 nearJoint nearJointMeasurable positiveScale).const_mul (1 - a)),
          integral_const_mul, integral_const_mul]
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun input => by
          dsimp only [jointWeighted]
          ring
  rw [target] at weightedLimit
  refine ⟨outputMeasurable, selectedL1, rawL1, boundaryL1, ?_, pairing, ?_⟩
  · intro scale positiveScale
    apply (profileL1 scale positiveScale).congr
    exact Filter.Eventually.of_forall fun input =>
      congrArg (fun value : ℝ => value * weight scale input) (sameTest input)
  · have scaled := weightedLimit.const_mul factor
    rw [pairing] at scaled
    apply scaled.congr'
    apply Filter.Eventually.of_forall
    intro scale
    dsimp only
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun input =>
      congrArg (fun value : ℝ => value * weight scale input) (sameTest input)

end

end Boltzmann.Molecule.ActualFixedTopPairWeightedProfilePairing
