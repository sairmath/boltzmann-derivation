module

public import Boltzmann.HardSphere.Section5OriginalAllOReplayNaturality
public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage
public import Boltzmann.Molecule.AssociatedReductionFinitePredecessors

/-!
# Naturality of the actual original mixed unsigned operator

Both operators use their OWN genuine AllO replay and original mixed named
support. All-time replay and support covariance are upgraded to ORIGINAL
output-fiber equality by actual-reduction physical null-image control.
Even the reindexed source is a genuine target-coordinate actual reduction,
so no global selected-flow measure preservation is used. The comparison
retains one output conull set before all real densities; absolute fiber
summability comes from actual physical finite predecessors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5OriginalUnsignedOperatorNaturality
open Classical Boltzmann.Molecule MeasureTheory Set
open Section5OriginalAllOReplayNaturality
open scoped NNReal ENNReal
noncomputable section

/-- Supported endpoint agreement upgrades to the literal output fibers
after removing both actual null images. The resulting output conull set
precedes every density; finite supported predecessors give summability. -/
theorem ae_raw_fibers_of_supported_null_images
    {X : Type*} [MeasureSpace X] (first second : X → X) (firstSupport secondSupport : Set X)
    (good : ∀ᵐ initial ∂volume,
      (initial ∈ firstSupport ↔ initial ∈ secondSupport) ∧
        (initial ∈ firstSupport → first initial = second initial))
    (firstNull : ∀ bad : Set X, volume bad = 0 → volume (first '' (bad ∩ firstSupport)) = 0)
    (secondNull : ∀ bad : Set X, volume bad = 0 → volume (second '' (bad ∩ secondSupport)) = 0)
    (finiteFirst : ∀ output, {initial | first initial = output ∧ initial ∈ firstSupport}.Finite) :
    ∀ᵐ output : X ∂volume,
      (∀ density : X → ℝ,
        Summable (fun initial : {initial // first initial = output} =>
          firstSupport.indicator (fun x => |density x|) initial.1) ∧
        Summable (fun initial : {initial // second initial = output} =>
          secondSupport.indicator (fun x => |density x|) initial.1) ∧
        (∑' initial : {initial // first initial = output}, firstSupport.indicator density initial.1) =
          ∑' initial : {initial // second initial = output}, secondSupport.indicator density initial.1) ∧
      ∀ weight : X → ℝ≥0∞,
        (∑' initial : {initial // first initial = output}, firstSupport.indicator weight initial.1) =
          ∑' initial : {initial // second initial = output}, secondSupport.indicator weight initial.1 := by
  let regular := fun initial => (initial ∈ firstSupport ↔ initial ∈ secondSupport) ∧
    (initial ∈ firstSupport → first initial = second initial)
  let bad := {initial | ¬regular initial}
  have badNull : volume bad = 0 := ae_iff.mp good
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (firstNull bad badNull),
    measure_eq_zero_iff_ae_notMem.mp (secondNull bad badNull)] with output avoidsFirst avoidsSecond
  have indicators {E : Type} [Zero E] (density : X → E) :
      {initial | first initial = output}.indicator (firstSupport.indicator density) =
        {initial | second initial = output}.indicator (secondSupport.indicator density) := by
    funext initial
    by_cases agrees : regular initial
    · by_cases supported : initial ∈ firstSupport
      · have secondSupported := agrees.1.mp supported
        have same := agrees.2 supported
        simp only [indicator_apply, mem_ofPred_eq, ite_eq_left supported, ite_eq_left secondSupported, same]
      · have secondUnsupported := mt agrees.1.mpr supported
        simp only [indicator_apply, mem_ofPred_eq, ite_eq_right supported, ite_eq_right secondUnsupported, ite_self]
    · have firstZero : {initial | first initial = output}.indicator (firstSupport.indicator density) initial = 0 := by
        by_cases supported : initial ∈ firstSupport
        · have absent : first initial ≠ output := fun equal =>
            avoidsFirst ⟨initial, ⟨agrees, supported⟩, equal⟩
          simp only [indicator_apply, mem_ofPred_eq, ite_eq_right absent]
        · simp only [indicator_apply, mem_ofPred_eq, ite_eq_right supported, ite_self]
      have secondZero : {initial | second initial = output}.indicator (secondSupport.indicator density) initial = 0 := by
        by_cases supported : initial ∈ secondSupport
        · have absent : second initial ≠ output := fun equal =>
            avoidsSecond ⟨initial, ⟨agrees, supported⟩, equal⟩
          simp only [indicator_apply, mem_ofPred_eq, ite_eq_right absent]
        · simp only [indicator_apply, mem_ofPred_eq, ite_eq_right supported, ite_self]
      rw [firstZero, secondZero]
  have firstSummable (density : X → ℝ) :
      Summable (fun initial : {initial // first initial = output} => firstSupport.indicator density initial.1) := by
    apply (summable_subtype_iff_indicator (s := {initial | first initial = output})
      (f := firstSupport.indicator density)).mpr
    apply summable_of_hasFiniteSupport
    apply (finiteFirst output).subset
    intro initial nonzero
    change {initial | first initial = output}.indicator (firstSupport.indicator density) initial ≠ 0 at nonzero
    by_cases atOutput : first initial = output
    · by_cases supported : initial ∈ firstSupport
      · exact ⟨atOutput, supported⟩
      · exact False.elim (nonzero (by simp only [indicator_apply, mem_ofPred_eq, ite_eq_left atOutput, ite_eq_right supported]))
    · exact False.elim (nonzero (by simp only [indicator_apply, mem_ofPred_eq, ite_eq_right atOutput]))
  have secondSummable (density : X → ℝ) :
      Summable (fun initial : {initial // second initial = output} => secondSupport.indicator density initial.1) := by
    have total : Summable ({initial | first initial = output}.indicator (firstSupport.indicator density)) :=
      (summable_subtype_iff_indicator (s := {initial | first initial = output})
        (f := firstSupport.indicator density)).mp (firstSummable density)
    rw [indicators density] at total
    exact (summable_subtype_iff_indicator (s := {initial | second initial = output})
      (f := secondSupport.indicator density)).mpr total
  constructor
  · intro density
    refine ⟨firstSummable (fun x => |density x|), secondSummable (fun x => |density x|), ?_⟩
    calc
      _ = ∑' initial, {initial | first initial = output}.indicator
          (firstSupport.indicator density) initial := tsum_subtype _ _
      _ = ∑' initial, {initial | second initial = output}.indicator
          (secondSupport.indicator density) initial := by rw [indicators density]
      _ = _ := (tsum_subtype _ _).symm
  · intro weight
    calc
      _ = ∑' initial, {initial | first initial = output}.indicator
          (firstSupport.indicator weight) initial := tsum_subtype _ _
      _ = ∑' initial, {initial | second initial = output}.indicator
          (secondSupport.indicator weight) initial := by rw [indicators weight]
      _ = _ := (tsum_subtype _ _).symm

/-- The actual unsigned original mixed operator for any genuine complete
O-deletion choice, with its OWN original named reduction indicator. -/
def originalUnsignedOperator {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) : ℝ :=
  let replay := originalAllOReplay deleted labels hd positive
  ∑' initial : {initial // replay initial (associatedTransportTime data tau.1) = output},
    {initial | ∃ actual : AssociatedTopologicalReduction data epsilon (replay initial) tau.1,
      actual.lineParticleEquiv = labels}.indicator density initial.1

private theorem replay_zero {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (initial : Configuration d data.incidence.lineCount) :
    originalAllOReplay deleted labels hd positive initial 0 = initial := by
  funext particle
  unfold originalAllOReplay
  rw [ModifiedDynamicsRegularRealization.trajectory_zero]
  exact deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply initial particle

private def reindexedFiberEquiv {X Y : Type*} (chart : Y ≃ X) (flow : X → X) (output : Y) :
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

/-- Actual unsigned original mixed operators are covariant under the
true molecule-data map with compatible normalized charts. No flow or
support identity, measurable selected flow, full certified realization or
fiber-summability hypothesis is supplied. ONE output conull set works
before ALL real densities, with the actual original coordinate pullback. -/
theorem ae_originalUnsignedOperator_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (first : AllODeletedCMolecule source) (second : AllODeletedCMolecule target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d target.incidence.lineCount ∂volume,
      ∀ density : Configuration d source.incidence.lineCount → ℝ,
        originalUnsignedOperator first sourceLabels hd positive tau density (iso.configurationEquiv d output) =
          originalUnsignedOperator second targetLabels hd positive tau (density ∘ iso.configurationEquiv d) output := by
  let chart := iso.configurationEquiv d
  let sourceReplay := originalAllOReplay first sourceLabels hd positive
  let targetReplay := originalAllOReplay second targetLabels hd positive
  let sourceEndpoint := fun initial => sourceReplay initial (associatedTransportTime source tau.1)
  let targetEndpoint := fun initial => targetReplay initial (associatedTransportTime target tau.1)
  let movedEndpoint := fun initial => chart.symm (sourceEndpoint (chart initial))
  let sourceSupport := {initial | ∃ actual : AssociatedTopologicalReduction source epsilon (sourceReplay initial) tau.1,
    actual.lineParticleEquiv = sourceLabels}
  let targetSupport := {initial | ∃ actual : AssociatedTopologicalReduction target epsilon (targetReplay initial) tau.1,
    actual.lineParticleEquiv = targetLabels}
  let movedSupport := chart ⁻¹' sourceSupport
  let movedReplay := fun initial time => chart.symm (sourceReplay (chart initial) time)
  have movedConjugate (initial : Configuration d target.incidence.lineCount) :
      TrajectoryConjugate (sourceReplay (chart initial)) (movedReplay initial) iso.lineFinEquiv := by
    intro time particle
    have equal := congrFun (chart.apply_symm_apply (sourceReplay (chart initial) time)) particle
    exact equal.symm
  have movedZero (initial : Configuration d target.incidence.lineCount) : movedReplay initial 0 = initial := by
    change chart.symm (originalAllOReplay first sourceLabels hd positive (chart initial) 0) = initial
    rw [replay_zero, chart.symm_apply_apply]
  have movedQuery (initial : Configuration d target.incidence.lineCount) :
      movedReplay initial (associatedTransportTime target tau.1) = movedEndpoint initial := by
    change chart.symm (sourceReplay (chart initial) (associatedTransportTime target tau.1)) = _
    rw [← associatedTransportTime_eq_of_bounds iso.bounds_eq tau.1]
  have targetZero (initial : Configuration d target.incidence.lineCount) : targetReplay initial 0 = initial :=
    replay_zero second targetLabels hd positive initial
  have queryIn : associatedTransportTime target tau.1 ∈ associatedReductionTimeWindow target tau.1 :=
    ⟨zero_le, le_rfl⟩
  have compare := ae_raw_fibers_of_supported_null_images targetEndpoint movedEndpoint targetSupport movedSupport
    (by
      filter_upwards [ae_originalAllOReplay_iso iso first second sourceLabels targetLabels compatible hd positive,
        ae_originalAllOReplay_named_support_iso iso first second sourceLabels targetLabels compatible hd positive]
        with initial conjugate supports
      constructor
      · exact (supports tau).symm
      · intro _supported
        apply chart.injective
        rw [chart.apply_symm_apply]
        change chart (targetReplay initial (associatedTransportTime target tau.1)) =
          sourceReplay (chart initial) (associatedTransportTime source tau.1)
        rw [associatedTransportTime_eq_of_bounds iso.bounds_eq tau.1]
        funext particle
        exact (conjugate (associatedTransportTime target tau.1) particle).symm)
    (by
      intro bad badNull
      have imageNull := volume_associatedReduction_physicalQuery_image_eq_zero
        (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1
        (associatedTransportTime target tau.1) queryIn bad badNull
      apply measure_mono_null _ imageNull
      rintro output ⟨initial, ⟨inBad, actual, _named⟩, rfl⟩
      refine ⟨targetReplay initial, actual, ?_, rfl⟩
      rw [targetZero]
      exact inBad)
    (by
      intro bad badNull
      have imageNull := volume_associatedReduction_physicalQuery_image_eq_zero
        (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1
        (associatedTransportTime target tau.1) queryIn bad badNull
      apply measure_mono_null _ imageNull
      rintro output ⟨initial, ⟨inBad, actual, _named⟩, rfl⟩
      refine ⟨movedReplay initial,
        actual.isoTransport iso (movedConjugate initial) second.deletion.source_wellFormed, ?_, ?_⟩
      · rw [movedZero]
        exact inBad
      · exact (movedQuery initial).symm)
    (by
      intro output
      apply (finite_associatedReduction_physicalQuery_predecessors tau.1
        (associatedTransportTime target tau.1) queryIn output).subset
      rintro initial ⟨atOutput, actual, _named⟩
      exact ⟨targetReplay initial, actual, targetZero initial, atOutput⟩)
  filter_upwards [compare] with output comparison
  intro density
  have reindexed := (reindexedFiberEquiv chart sourceEndpoint output).tsum_eq
    (fun initial => sourceSupport.indicator density initial.1)
  have identity : (∑' initial : {initial // movedEndpoint initial = output},
      movedSupport.indicator (density ∘ chart) initial.1) =
      ∑' initial : {initial // movedEndpoint initial = output},
        sourceSupport.indicator density (chart initial.1) := by
    apply tsum_congr
    intro initial
    simp only [movedSupport, indicator_apply, mem_preimage, Function.comp_apply]
  have equality := (comparison.1 (density ∘ chart)).2.2
  exact reindexed.symm.trans (identity.symm.trans equality.symm)

end
end Boltzmann.HardSphere.Section5OriginalUnsignedOperatorNaturality
