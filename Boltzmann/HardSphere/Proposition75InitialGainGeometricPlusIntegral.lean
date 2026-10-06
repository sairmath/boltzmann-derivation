module

public import Boltzmann.HardSphere.Section5InitialGainGeometricMajorant
public import Boltzmann.HardSphere.Section5PrescribedReplayRawLIntegral
public import Boltzmann.Molecule.Section5ActualAllOLayerReplay
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini
public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationIntegralSource

/-!
# The mixed geometric whole is bounded by its original full PLUS mass

This is the direction of Proposition 7.5 needed by the class-rate consumer.
Every predecessor supported by the original mixed geometric reduction has
the same closed history, and hence the same endpoint, on its actual AllO
causal replay. The original physical reduction event contains that input.
The original physical null-image theorem removes every bad predecessor on
one output conull set. The resulting inequality concerns the complete raw
fiber, rather than a chosen predecessor or a supplied transport law.

The existing causal nonnegative raw-transfer theorem integrates the same
physical event and weight. The actual root/nonroot chart then gives the
root L1 inequality. The previously proved physical full-PLUS identity and
the full-molecule epsilon algebra supply the final functional. The isolated
initial gain is retained once, with all original links and birth clocks.

No reverse prescribed-support equivalence is asserted. In particular, the
extra geometric past-residual gate is not assumed absent for an arbitrary
full mixed molecule. Neither an all-C hypothesis, flow measurability, an
integral law, a target identity nor a quantitative rate is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition75InitialGainGeometricPlusIntegral
open Classical Boltzmann.Molecule MeasureTheory Set
open Definition322323GeometricDynamicsIntegral
open Section5InitialGainGeometricMajorant
open scoped NNReal ENNReal BigOperators
noncomputable section

private def originalCausalEndpoint {data : MoleculeData}
    (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    Configuration d data.incidence.lineCount → Configuration d data.incidence.lineCount :=
  let chart := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d
  fun initial => chart.symm ((alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning
      (deleted.deletion.transportNormalizedLineLabeling labels))).flowMap
        (associatedTransportTime data tau.1) (chart initial))

private def physicalEvent {data : MoleculeData} {d : ℕ} (epsilon : ℝ)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling data.incidence) :
    Set (Configuration d data.incidence.lineCount) :=
  definition73PhysicalLabeledReductionTimeSet data epsilon tau labels
    (definition73RealAssociatedTimeDomain data.layers tau)

private theorem ae_geometric_supported_endpoint
    {data : MoleculeData} (wf : data.WellFormed)
    (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      initial ∈ geometricReductionSupport deleted labels hd positive tau →
        geometricAllOTrajectory deleted labels hd positive tau initial
            (associatedTransportTime data tau.1) =
          originalCausalEndpoint deleted labels hd positive tau initial ∧
        initial ∈ physicalEvent epsilon tau labels := by
  let schedule := wf.parentAcyclic.definition73AtomLinearization
  let presentations := wf.definition73AtomBranchPresentationFamily
  filter_upwards
    [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
      deleted.deletion hd positive tau lowest labels presentations schedule,
     schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      wf.linePathWellFormed presentations
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau]
    with initial history generic
  rintro ⟨actual, named⟩
  have initialized := geometricAllOTrajectory_zero deleted labels hd positive tau initial
  obtain ⟨_outside, _targetActual, _targetNamed, _targetDomain, same⟩ :=
    history _ actual initialized named
  have domain := (generic _ actual initialized).2.1
  refine ⟨?_, _, actual, initialized, named, domain⟩
  let chart := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d
  apply chart.injective
  change chart (geometricAllOTrajectory deleted labels hd positive tau initial
    (associatedTransportTime data tau.1)) = chart (chart.symm _)
  rw [chart.apply_symm_apply]
  funext particle
  obtain ⟨original, rfl⟩ := (finCongr deleted.deletion.lineCount_eq).surjective particle
  rw [deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply]
  exact (same (associatedTransportTime data tau.1) le_rfl original).symm

/-- The output exceptional set is discarded by its actual supported
physical image, so every remaining supported predecessor is retained. -/
private theorem ae_geometricUnsignedOperator_le_physicalFiber
    {data : MoleculeData} (wf : data.WellFormed)
    (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d data.incidence.lineCount ∂volume,
      ∀ density : Configuration d data.incidence.lineCount → ℝ,
        (∀ initial, 0 ≤ density initial) →
        ENNReal.ofReal (geometricUnsignedOperator deleted labels hd positive tau density output) ≤
          ∑' initial : {initial //
            originalCausalEndpoint deleted labels hd positive tau initial = output},
            (physicalEvent epsilon tau labels).indicator
              (fun initial => ENNReal.ofReal (density initial)) initial.1 := by
  let first := fun initial => geometricAllOTrajectory deleted labels hd positive tau initial
    (associatedTransportTime data tau.1)
  let second := originalCausalEndpoint deleted labels hd positive tau
  let support := geometricReductionSupport deleted labels hd positive tau
  let physical : Set (Configuration d data.incidence.lineCount) := physicalEvent epsilon tau labels
  let good := fun initial => initial ∈ support → first initial = second initial ∧ initial ∈ physical
  let bad := {initial | ¬good initial}
  have badNull : volume bad = 0 :=
    ae_iff.mp (ae_geometric_supported_endpoint wf deleted labels lowest hd positive tau)
  have supportedImageNull : volume (first '' (bad ∩ support)) = 0 := by
    have physicalNull := volume_associatedReduction_physicalQuery_image_eq_zero
      (data := data) (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1
      (associatedTransportTime data tau.1) ⟨zero_le, le_rfl⟩ bad badNull
    apply measure_mono_null _ physicalNull
    rintro output ⟨initial, ⟨discarded, actual, _named⟩, rfl⟩
    refine ⟨geometricAllOTrajectory deleted labels hd positive tau initial, actual, ?_, rfl⟩
    rw [geometricAllOTrajectory_zero]
    exact discarded
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp supportedImageNull] with output avoids
  intro density nonnegative
  have ofRealSum :
      ENNReal.ofReal (geometricUnsignedOperator deleted labels hd positive tau density output) =
        ∑' initial : {initial // first initial = output},
          support.indicator (fun initial => ENNReal.ofReal (density initial)) initial.1 := by
    change ENNReal.ofReal (∑' initial : {initial // first initial = output},
        support.indicator density initial.1) = _
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun initial => by
        by_cases member : initial.1 ∈ support
        · rw [indicator_of_mem member]; exact nonnegative initial.1
        · rw [indicator_of_notMem member])
      (summable_geometricSupportedFiber deleted labels hd positive tau density output)]
    apply tsum_congr
    intro initial
    change ENNReal.ofReal (support.indicator density initial.1) =
      support.indicator (fun initial => ENNReal.ofReal (density initial)) initial.1
    by_cases member : initial.1 ∈ support
    · simp only [indicator_of_mem member]
    · simp only [indicator_of_notMem member, ENNReal.ofReal_zero]
  rw [ofRealSum]
  change (∑' initial : ↑{initial | first initial = output},
      support.indicator (fun initial => ENNReal.ofReal (density initial)) initial.1) ≤
    ∑' initial : ↑{initial | second initial = output},
      physical.indicator (fun initial => ENNReal.ofReal (density initial)) initial.1
  rw [tsum_subtype {initial | first initial = output}
      (support.indicator (fun initial => ENNReal.ofReal (density initial))),
    tsum_subtype {initial | second initial = output}
      (physical.indicator (fun initial => ENNReal.ofReal (density initial)))]
  apply ENNReal.tsum_le_tsum
  intro initial
  by_cases supported : initial ∈ support
  · by_cases atOutput : first initial = output
    · have agrees : good initial := by
        by_contra fails
        exact avoids ⟨initial, ⟨fails, supported⟩, atOutput⟩
      obtain ⟨endpoint, inPhysical⟩ := agrees supported
      have secondOutput : second initial = output := endpoint.symm.trans atOutput
      simp only [indicator_apply, mem_ofPred_eq, ite_eq_left atOutput, ite_eq_left secondOutput,
        ite_eq_left supported, ite_eq_left inPhysical]
      exact le_rfl
    · simp only [indicator_apply, mem_ofPred_eq, ite_eq_right atOutput, zero_le]
  · simp only [indicator_apply, ite_eq_right supported, ite_self, zero_le]

private def reindexedFiberEquiv {X Y : Type*} (chart : X ≃ Y)
    (flow : Y → Y) (output : X) :
    {initial // chart.symm (flow (chart initial)) = output} ≃
      {initial // flow initial = chart output} where
  toFun initial := ⟨chart initial.1, by
    apply chart.symm.injective
    rw [chart.symm_apply_apply]
    exact initial.2⟩
  invFun initial := ⟨chart.symm initial.1, by
    rw [chart.apply_symm_apply, initial.2, chart.symm_apply_apply]⟩
  left_inv initial := Subtype.ext (chart.symm_apply_apply initial.1)
  right_inv initial := Subtype.ext (chart.apply_symm_apply initial.1)

private theorem originalCausalEndpoint_rawFiber_lintegral
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (weight : Configuration d data.incidence.lineCount → ℝ≥0∞)
    (measurable : AEMeasurable weight volume) :
    AEMeasurable (fun output =>
      ∑' initial : {initial // originalCausalEndpoint deleted labels hd positive tau initial = output},
        weight initial.1) volume ∧
      (∫⁻ output, ∑' initial :
        {initial // originalCausalEndpoint deleted labels hd positive tau initial = output},
          weight initial.1) = ∫⁻ initial, weight initial := by
  let chart := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d
  have preserving : MeasurePreserving chart volume volume :=
    volume_measurePreserving_piCongrLeft
      (fun _ : Fin deleted.target.incidence.lineCount => PhasePoint d)
      (finCongr deleted.deletion.lineCount_eq)
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let replay := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning targetLabels)
  let query := associatedTransportTime data tau.1
  let targetWeight := weight ∘ chart.symm
  let targetFiber := fun output =>
    ∑' initial : {initial // replay.flowMap query initial = output}, targetWeight initial.1
  have targetMeasurable : AEMeasurable targetWeight volume :=
    measurable.comp_quasiMeasurePreserving (preserving.symm chart).quasiMeasurePreserving
  obtain ⟨fiberMeasurable, mass⟩ := section5_prescribedReplay_rawFiber_aemeasurable_and_lintegral
    deleted.deletion.target_wellFormed hd positive targetLabels query targetWeight targetMeasurable
  have fiberEq (output : Configuration d data.incidence.lineCount) :
      (∑' initial : {initial // originalCausalEndpoint deleted labels hd positive tau initial = output},
        weight initial.1) = targetFiber (chart output) := by
    have moved := (reindexedFiberEquiv chart.toEquiv (replay.flowMap query) output).tsum_eq
      (fun initial => targetWeight initial.1)
    change (∑' initial : {initial // chart.symm (replay.flowMap query (chart initial)) = output},
      weight initial.1) = targetFiber (chart output)
    change (∑' initial : {initial // chart.symm (replay.flowMap query (chart initial)) = output},
      weight (chart.symm (chart initial.1))) = targetFiber (chart output) at moved
    simpa only [chart.symm_apply_apply] using moved
  constructor
  · have pulled := fiberMeasurable.comp_quasiMeasurePreserving preserving.quasiMeasurePreserving
    exact pulled.congr (Filter.Eventually.of_forall (fun output => (fiberEq output).symm))
  · calc
      _ = ∫⁻ output, targetFiber (chart output) := lintegral_congr fiberEq
      _ = ∫⁻ output, targetFiber output :=
        preserving.lintegral_comp_emb chart.measurableEmbedding targetFiber
      _ = ∫⁻ initial, targetWeight initial := mass
      _ = ∫⁻ initial, weight initial :=
        (preserving.symm chart).lintegral_comp_emb chart.symm.measurableEmbedding weight

private theorem rootMass_le_physicalInput
    {data : MoleculeData} (wf : data.WellFormed)
    (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (gain : InitialGainSet data)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention) :
    (∫⁻ root : MoleculeRootConfiguration d data,
      initialGainGeometricUnsignedIntegral gain deleted labels lowest hd positive tau fA boundary root) ≤
      ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) *
        ∫⁻ initial in physicalEvent epsilon tau labels,
          ENNReal.ofReal |gain.associatedInputQ lowest labels tau fA
            (AdmissibleInitialLinkFactor.ofBoundary wf labels epsilon boundary) initial| := by
  let links := AdmissibleInitialLinkFactor.ofBoundary (d := d) wf labels epsilon boundary
  let density := fun initial => |gain.associatedInputQ lowest labels tau fA links initial|
  let physical : Set (Configuration d data.incidence.lineCount) := physicalEvent epsilon tau labels
  have physicalMeasurable : NullMeasurableSet physical volume :=
    wf.nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet hd lowest labels
      wf.definition73AtomBranchPresentationFamily tau positive
      (definition73RealAssociatedTimeDomain data.layers tau) (fun _ inside => inside)
      wf.parentAcyclic.definition73AtomLinearization
      (measurableSet_definition73RealAssociatedTimeDomain data.layers tau)
  have densityMeasurable : Measurable (fun initial => ENNReal.ofReal (density initial)) :=
    (measurable_const.mul (measurable_associatedInputQ lowest labels tau fA links)).abs.ennreal_ofReal
  let weight := physical.indicator (fun initial => ENNReal.ofReal (density initial))
  let transferred := fun output =>
    ∑' initial : {initial // originalCausalEndpoint deleted labels hd positive tau initial = output},
      weight initial.1
  obtain ⟨transferredMeasurable, mass⟩ := originalCausalEndpoint_rawFiber_lintegral
    deleted labels hd positive tau weight (densityMeasurable.aemeasurable.indicator₀ physicalMeasurable)
  have comparison : ∀ᵐ output : Configuration d data.incidence.lineCount ∂volume,
      ENNReal.ofReal (geometricUnsignedOperator deleted labels hd positive tau density output) ≤
        transferred output := by
    filter_upwards [ae_geometricUnsignedOperator_le_physicalFiber wf deleted labels lowest hd positive tau]
      with output compares
    exact compares density (fun initial => abs_nonneg _)
  letI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d data)) := Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d data)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d data labels
  have preserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d data))) volume :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d data labels).symm
  have assembledMeasurable : AEMeasurable
      (fun parts : MoleculeRootConfiguration d data × MoleculeNonrootConfiguration d data =>
        transferred (assembleMoleculeConfiguration labels parts))
      ((volume : Measure (MoleculeRootConfiguration d data)).prod volume) := by
    have pulled : AEMeasurable (transferred ∘ chart.symm)
        ((volume : Measure (MoleculeRootConfiguration d data)).prod volume) :=
      transferredMeasurable.comp_quasiMeasurePreserving preserving.quasiMeasurePreserving
    have read : transferred ∘ chart.symm =
        (fun parts => transferred (assembleMoleculeConfiguration labels parts)) := by
      funext parts
      change transferred (chart.symm parts) = _
      rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply]
    rw [read] at pulled
    exact pulled
  have sections : ∀ᵐ root : MoleculeRootConfiguration d data ∂volume,
      ∀ᵐ nonroot : MoleculeNonrootConfiguration d data ∂volume,
        ENNReal.ofReal (geometricUnsignedOperator deleted labels hd positive tau density
          (assembleMoleculeConfiguration labels (root, nonroot))) ≤
          transferred (assembleMoleculeConfiguration labels (root, nonroot)) := by
    have joint := preserving.quasiMeasurePreserving.ae comparison
    have atParts : ∀ᵐ parts : MoleculeRootConfiguration d data × MoleculeNonrootConfiguration d data
        ∂((volume : Measure (MoleculeRootConfiguration d data)).prod volume),
        ENNReal.ofReal (geometricUnsignedOperator deleted labels hd positive tau density
          (assembleMoleculeConfiguration labels parts)) ≤
            transferred (assembleMoleculeConfiguration labels parts) := by
      simpa only [chart, moleculeConfigurationSplitMeasurableEquiv_symm_apply] using joint
    exact Measure.ae_ae_of_ae_prod atParts
  have integralComparison :
      (∫⁻ root : MoleculeRootConfiguration d data,
        ∫⁻ nonroot : MoleculeNonrootConfiguration d data,
          ENNReal.ofReal (geometricUnsignedOperator deleted labels hd positive tau density
            (assembleMoleculeConfiguration labels (root, nonroot)))) ≤
        ∫⁻ root : MoleculeRootConfiguration d data,
          ∫⁻ nonroot : MoleculeNonrootConfiguration d data,
            transferred (assembleMoleculeConfiguration labels (root, nonroot)) := by
    apply lintegral_mono_ae
    filter_upwards [sections] with root sectionComparison
    exact lintegral_mono_ae sectionComparison
  change (∫⁻ root : MoleculeRootConfiguration d data,
    ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) * _) ≤ _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right integralComparison _).trans ?_
  apply le_of_eq
  congr 1
  calc
    _ = ∫⁻ parts : MoleculeRootConfiguration d data × MoleculeNonrootConfiguration d data,
        transferred (assembleMoleculeConfiguration labels parts)
        ∂((volume : Measure (MoleculeRootConfiguration d data)).prod volume) :=
      (lintegral_prod _ assembledMeasurable).symm
    _ = ∫⁻ output, transferred output := by
      simpa only [chart, moleculeConfigurationSplitMeasurableEquiv_symm_apply] using
        preserving.lintegral_comp_emb chart.symm.measurableEmbedding transferred
    _ = ∫⁻ initial, weight initial := mass
    _ = _ := lintegral_indicator₀ physicalMeasurable _

/-- The actual mixed whole geometric root mass is bounded by its SAME
full Definition 7.3 approved-PLUS functional. This is the rate-consumer
direction of Proposition 7.5, with precisely the actual root epsilon
factor and the original isolated gain consumed once. -/
theorem proposition75_initialGainGeometricUnsignedIntegral_lintegral_le_fullPLUS
    {data : MoleculeData} (wf : data.WellFormed)
    (full : data.IsFull) (lowest : data.layers.bounds.ellLo = 1)
    (gain : InitialGainSet data) (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention) :
    (∫⁻ root : MoleculeRootConfiguration d data,
      initialGainGeometricUnsignedIntegral gain deleted labels lowest.symm.le hd positive tau fA boundary root) ≤
      ENNReal.ofReal (epsilon ^ (((d - 1 : ℕ) : ℤ) * (Fintype.card (RootLine data.layers) : ℤ))) *
        ENNReal.ofReal (gain.factor d epsilon) *
          wf.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
            full wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily epsilon
            (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
              (definition73FullProofPlusMagnitudeInput full lowest.symm.le labels tau fA
                (AdmissibleInitialLinkFactor.ofBoundary wf labels epsilon boundary)) input)) := by
  let links := AdmissibleInitialLinkFactor.ofBoundary (d := d) wf labels epsilon boundary
  let physical : Set (Configuration d data.incidence.lineCount) := physicalEvent epsilon tau labels
  let physicalMass := ∫⁻ initial in physical,
    ENNReal.ofReal (absoluteAssociatedInputQ lowest.symm.le labels tau fA links initial)
  have gainMass : (∫⁻ initial in physical,
      ENNReal.ofReal |gain.associatedInputQ lowest.symm.le labels tau fA links initial|) =
      ENNReal.ofReal (gain.factor d epsilon) * physicalMass := by
    calc
      _ = ∫⁻ initial in physical, ENNReal.ofReal (gain.factor d epsilon) *
          ENNReal.ofReal (absoluteAssociatedInputQ lowest.symm.le labels tau fA links initial) := by
        apply lintegral_congr
        intro initial
        change ENNReal.ofReal |gain.factor d epsilon *
          associatedInputQ lowest.symm.le labels tau fA links initial| = _
        rw [abs_mul, abs_of_pos (gain.factor_pos d positive),
          ENNReal.ofReal_mul (gain.factor_pos d positive).le]
        rfl
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have factor : ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) =
      ENNReal.ofReal (epsilon ^ (((d - 1 : ℕ) : ℤ) * (Fintype.card (RootLine data.layers) : ℤ))) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) := by
    rw [← ENNReal.ofReal_mul (zpow_pos positive _).le]
    apply congrArg ENNReal.ofReal
    have algebra := proposition75_full_epsilon_prefactor_algebra d data wf full
      (Equiv.refl (RootLine data.layers)) positive
    rw [definition75_nonrootCarrier_card_eq_nonrootLineNumber] at algebra
    calc
      associatedIntegralEpsilonFactor d data epsilon =
          epsilon ^ (-((d - 1 : ℕ) : ℤ) * (data.layers.nonrootLineNumber : ℤ)) := by
        unfold associatedIntegralEpsilonFactor associatedIntegralEpsilonExponent
        congr 1
        push_cast
        ring
      _ = _ := algebra.symm
  have fullIdentity := Boltzmann.Estimates.Section6ActualPositiveLayerTruncationIntegralSource.fullPLUS_eq_physicalInput
    hd wf full lowest positive labels tau fA links wf.definition73AtomBranchPresentationFamily
    wf.parentAcyclic.definition73AtomLinearization
  have bound := rootMass_le_physicalInput wf deleted labels lowest.symm.le hd positive tau gain fA boundary
  rw [gainMass, factor] at bound
  change _ ≤ _ * _ * _
  rw [fullIdentity]
  exact bound.trans (le_of_eq (by
    dsimp only [physicalMass, physical, physicalEvent]
    ac_rfl))

end
end Boltzmann.HardSphere.Proposition75InitialGainGeometricPlusIntegral
