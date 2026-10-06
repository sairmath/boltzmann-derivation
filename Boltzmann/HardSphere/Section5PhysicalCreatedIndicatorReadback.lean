module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceOperator
public import Boltzmann.HardSphere.Section5AllOReplayReduction
public import Boltzmann.HardSphere.Section5OriginalAllOReplayNaturality
public import Boltzmann.HardSphere.Section5OriginalUnsignedOperatorNaturality
public import Boltzmann.Molecule.Section5ActualAllOLayerReplay

/-!
# Actual source-indicator readback on the original AllO replay

The physical created target has the complete original label set [N]. Its
canonical finite-line chart is therefore an actual volume-preserving
permutation of the full input configuration. The existing (5.10) multiplier
contains a certified reduction of the actual truncated partial trajectory.
On one physical-input conull set, that reduction gives an ORIGINAL mixed
reduction on the constructed AllO replay with the SAME original atom clocks.

This reads the existing multiplier's support, without defining a new weight
or assuming a flow/support equality. It does not identify an independently
supplied CertifiedMoleculePrescribedDynamics with this replay, remove the
remaining cluster/joined-pair factors, or construct the physical source
boundary. Those are separate from the support implication proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule MeasureTheory
open Section5OriginalAllOReplayNaturality
open scoped NNReal
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

private def physicalParticleEquiv
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    Fin target.1.data.incidence.lineCount ≃ Definition46ParticleLabel N :=
  let ambient := definition510Equation525PhysicalCreatedTargetExactAmbientRealization target
  (Identity.equivFin.symm.trans ambient.lineLabelEquiv).trans
    { toFun := Subtype.val
      invFun := fun label => ⟨label, by
        rw [definition510Equation525PhysicalCreatedTargetExactAmbientRealization_particleSet]
        exact Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The actual physical-label input chart of the existing created target.
Every original particle, including isolated empty lines, is retained. -/
def definition510PhysicalCreatedCanonicalInputEquiv
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (d : ℕ) : Definition51FullConfiguration d N ≃ᵐ Configuration d target.1.data.incidence.lineCount :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin target.1.data.incidence.lineCount => PhasePoint d)
    (physicalParticleEquiv target).symm

private theorem canonicalInput_preserves
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (d : ℕ) : MeasurePreserving (definition510PhysicalCreatedCanonicalInputEquiv target d) :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin target.1.data.incidence.lineCount => PhasePoint d)
    (physicalParticleEquiv target).symm

private theorem canonicalInput_apply
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (d : ℕ) (z0 : Definition51FullConfiguration d N)
    (particle : Fin target.1.data.incidence.lineCount) :
    definition510PhysicalCreatedCanonicalInputEquiv target d z0 particle =
      z0 (physicalParticleEquiv target particle) := by
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin target.1.data.incidence.lineCount => PhasePoint d)
    (physicalParticleEquiv target).symm z0 (physicalParticleEquiv target particle)
  rw [Equiv.symm_apply_apply] at read
  exact read

private theorem partial_initial
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (z0 : Definition51FullConfiguration d N) :
    definition57ExactMoleculePartialTrajectory truncated
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target) z0 0 =
      definition510PhysicalCreatedCanonicalInputEquiv target d z0 := by
  unfold definition57ExactMoleculePartialTrajectory
  rw [ModifiedDynamicsCertificate.initial]
  funext particle
  let ambient := definition510Equation525PhysicalCreatedTargetExactAmbientRealization target
  change z0 (((Fintype.equivFin (Definition51SubsetLabel ambient.particleSet)).symm
    ((Fintype.equivFin (Definition51SubsetLabel ambient.particleSet))
      (ambient.lineLabelEquiv (Identity.equivFin.symm particle)))).1) = _
  rw [Equiv.symm_apply_apply]
  exact (canonicalInput_apply target d z0 particle).symm

private theorem fullFlow_chart
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (z0 : Definition51FullConfiguration d N) (time : ℝ≥0) :
    definition510PhysicalCreatedCanonicalInputEquiv target d
        (definition56TruncatedFullFlowMap truncated time z0) =
      definition57ExactMoleculePartialTrajectory truncated
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target) z0 time := by
  rw [definition56TruncatedFullFlowMap, definition51FullFlowMap,
    ← definition510Equation525PhysicalCreatedTargetExactAmbientRealization_particleSet target]
  funext particle
  rw [canonicalInput_apply]
  let ambient := definition510Equation525PhysicalCreatedTargetExactAmbientRealization target
  change definition51ExtendedPartialFlowMap truncated.partialDynamics ambient.particleSet time z0
    (ambient.lineLabelEquiv (Identity.equivFin.symm particle)).1 = _
  erw [definition51ExtendedPartialFlowMap_apply_mem _ _ _ _ _
    (ambient.lineLabelEquiv (Identity.equivFin.symm particle)).2]
  rfl

private theorem schedule_labels
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    {M : Definition57OneLayerMolecule ell} {ambient : Definition57ExactAmbientRealization N M}
    {z0 : Definition51FullConfiguration d N}
    (schedule : Definition57ExactCertifiedOverlapSchedule truncated M ambient z0) :
    schedule.reduction.lineParticleEquiv = Identity.equivFin := by
  apply Equiv.ext
  intro line
  let edge := (schedule.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have named := schedule.particleLines edge
  rw [schedule.reduction.segmentPiece_particle_eq_lineParticle,
    schedule.reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at named
  exact named

/-- The EXISTING created multiplier can be nonzero only on the genuine
original mixed replay support, on one physical-input conull set. The same
actual source schedule's complete original atom-time tuple is retained.
No source-flow equality or new indicator is supplied. -/
theorem ae_definition510PhysicalCreatedIndicator_originalAllO_readback
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (boundary : Definition510Equation525PhysicalCreatedCarrierBoundary target) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      definition57ExactTruncatedMoleculeIndicator truncated
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        boundary.toExactBoundary z0 ≠ 0 →
      ∃ schedule : Definition57ExactCertifiedOverlapSchedule truncated
          (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
          (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target) z0,
        ∃ actual : AssociatedTopologicalReduction target.1.data epsilon
          (originalAllOReplay boundary.clusters.globalDeletion Identity.equivFin hd positive
            (definition510PhysicalCreatedCanonicalInputEquiv target d z0)) tau.1,
          actual.lineParticleEquiv = Identity.equivFin ∧
            actual.absoluteClockAtomTimes = schedule.reduction.absoluteClockAtomTimes := by
  let deleted := boundary.clusters.globalDeletion
  let wf := target.1.wellFormed
  have lowest : 1 ≤ target.1.data.layers.bounds.ellLo := by
    rw [(definition510Equation525PhysicalCreatedTarget_isSingleLayerAt target).1]
    exact definition510Equation525PhysicalCreatedTarget_layerPositive target
  have replay := deleted.deletion.section5_ae_initial_labeledReduction_iff_allOReplay
    hd lowest Identity.equivFin wf.definition73AtomBranchPresentationFamily tau positive
    wf.parentAcyclic.definition73AtomLinearization
  filter_upwards [(canonicalInput_preserves target d).quasiMeasurePreserving.ae replay]
    with z0 readback
  intro active
  have order : Definition57ExactCertifiedOverlapOrderEvent truncated
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
      (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target) z0 := by
    by_contra absent
    apply active
    change _ * definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent truncated
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target) z0) = 0
    simp only [definition57PropositionIndicator, ite_eq_right absent, mul_zero]
  obtain ⟨schedule⟩ := order
  have original : definition510PhysicalCreatedCanonicalInputEquiv target d z0 ∈
      definition73PhysicalLabeledReductionTimeSet target.1.data epsilon tau Identity.equivFin
        {schedule.reduction.absoluteClockAtomTimes} :=
    ⟨_, schedule.reduction, partial_initial truncated target z0, schedule_labels schedule,
      Set.mem_singleton _⟩
  obtain ⟨actual, named, sameTimes⟩ := (readback {schedule.reduction.absoluteClockAtomTimes}).mp original
  exact ⟨schedule, actual, named, Set.mem_singleton_iff.mp sameTimes⟩

/-- On the support of the EXISTING multiplier, the actual truncated
partial trajectory and the constructed original AllO replay agree on the
entire closed one-layer interval, including its terminal configuration.
One physical-input conull set precedes all supported inputs and all times.
The independently supplied legacy source flow is not used. -/
theorem ae_definition510PhysicalCreatedIndicator_originalAllO_history
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (boundary : Definition510Equation525PhysicalCreatedCarrierBoundary target) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      definition57ExactTruncatedMoleculeIndicator truncated
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        boundary.toExactBoundary z0 ≠ 0 →
      ∀ query ≤ tau.1,
        originalAllOReplay boundary.clusters.globalDeletion Identity.equivFin hd positive
            (definition510PhysicalCreatedCanonicalInputEquiv target d z0) query =
          definition57ExactMoleculePartialTrajectory truncated
            (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
            (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target) z0 query := by
  let deleted := boundary.clusters.globalDeletion
  let wf := target.1.wellFormed
  have lowest : 1 ≤ target.1.data.layers.bounds.ellLo := by
    rw [(definition510Equation525PhysicalCreatedTarget_isSingleLayerAt target).1]
    exact definition510Equation525PhysicalCreatedTarget_layerPositive target
  have selected := AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest Identity.equivFin
    wf.definition73AtomBranchPresentationFamily wf.parentAcyclic.definition73AtomLinearization
  filter_upwards
    [ae_definition510PhysicalCreatedIndicator_originalAllO_readback hd positive tau truncated target boundary,
     (canonicalInput_preserves target d).quasiMeasurePreserving.ae selected]
    with z0 support history
  intro active query bounded
  obtain ⟨schedule, _⟩ := support active
  obtain ⟨_, _, _, _, same⟩ := history _ schedule.reduction
    (partial_initial truncated target z0) (schedule_labels schedule)
  have horizon : associatedTransportTime target.1.data tau.1 = tau.1 := by
    simp only [associatedTransportTime, associatedLayerCount,
      (definition510Equation525PhysicalCreatedTarget_isSingleLayerAt target).1,
      (definition510Equation525PhysicalCreatedTarget_isSingleLayerAt target).2,
      Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  exact funext (same query (horizon.symm ▸ bounded))

/-- The raw source fiber sum of the ACTUAL truncated partial endpoint,
with the EXISTING complete multiplier, is the genuine original unsigned
operator applied to that same multiplied density. Both sides keep every
original physical input. Actual mixed-reduction null images remove the
exceptional inputs from both fibers; one output conull set works for ALL
real densities. No supplied source-flow equality or summability is used. -/
theorem ae_definition510PhysicalCreatedIndicator_originalUnsigned_fibers
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (boundary : Definition510Equation525PhysicalCreatedCarrierBoundary target) :
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let indicator := definition57ExactTruncatedMoleculeIndicator truncated
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target) boundary.toExactBoundary
    let trajectory := definition57ExactMoleculePartialTrajectory truncated
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
      (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target)
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' initial : {initial // trajectory initial tau.1 = chart output},
          indicator initial.1 * density initial.1) =
        Section5OriginalUnsignedOperatorNaturality.originalUnsignedOperator
          boundary.clusters.globalDeletion Identity.equivFin hd positive tau
          (fun initial => indicator (chart.symm initial) * density (chart.symm initial))
          (chart output) := by
  dsimp only
  let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let indicator := definition57ExactTruncatedMoleculeIndicator truncated M boundary.toExactBoundary
  let trajectory := definition57ExactMoleculePartialTrajectory truncated M
    (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target)
  let partialTrajectory := fun initial => trajectory (chart.symm initial)
  let replay := originalAllOReplay boundary.clusters.globalDeletion Identity.equivFin hd positive
  let first := fun initial => partialTrajectory initial tau.1
  let second := fun initial => replay initial tau.1
  let support := {initial | indicator (chart.symm initial) ≠ 0}
  let replaySupport := {initial | ∃ actual : AssociatedTopologicalReduction target.1.data epsilon
    (replay initial) tau.1, actual.lineParticleEquiv = Identity.equivFin}
  have horizon : associatedTransportTime target.1.data tau.1 = tau.1 := by
    simp only [associatedTransportTime, associatedLayerCount,
      (definition510Equation525PhysicalCreatedTarget_isSingleLayerAt target).1,
      (definition510Equation525PhysicalCreatedTarget_isSingleLayerAt target).2,
      Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  have queryIn : tau.1 ∈ associatedReductionTimeWindow target.1.data tau.1 :=
    ⟨zero_le, horizon.symm.le⟩
  have partialZero (initial : Configuration d target.1.data.incidence.lineCount) :
      partialTrajectory initial 0 = initial := by
    exact (partial_initial truncated target (chart.symm initial)).trans (chart.apply_symm_apply initial)
  have replayZero (initial : Configuration d target.1.data.incidence.lineCount) :
      replay initial 0 = initial := by
    funext particle
    unfold replay originalAllOReplay
    rw [ModifiedDynamicsRegularRealization.trajectory_zero]
    exact boundary.clusters.globalDeletion.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply
      initial particle
  have partialActual (initial : Configuration d target.1.data.incidence.lineCount)
      (active : initial ∈ support) :
      Nonempty (AssociatedTopologicalReduction target.1.data epsilon (partialTrajectory initial) tau.1) := by
    have order : Definition57ExactCertifiedOverlapOrderEvent truncated M
        (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target)
        (chart.symm initial) := by
      by_contra absent
      apply active
      change _ * definition57PropositionIndicator
        (Definition57ExactCertifiedOverlapOrderEvent truncated M
          (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target)
          (chart.symm initial)) = 0
      simp only [definition57PropositionIndicator, ite_eq_right absent, mul_zero]
    obtain ⟨schedule⟩ := order
    exact ⟨schedule.reduction⟩
  have good : ∀ᵐ initial : Configuration d target.1.data.incidence.lineCount ∂volume,
      (initial ∈ support ↔ initial ∈ support ∩ replaySupport) ∧
        (initial ∈ support → first initial = second initial) := by
    have preserving := (canonicalInput_preserves target d).symm chart
    filter_upwards
      [preserving.quasiMeasurePreserving.ae
        (ae_definition510PhysicalCreatedIndicator_originalAllO_readback hd positive tau truncated target boundary),
       preserving.quasiMeasurePreserving.ae
        (ae_definition510PhysicalCreatedIndicator_originalAllO_history hd positive tau truncated target boundary)]
      with initial readback history
    simp only [chart, MeasurableEquiv.apply_symm_apply] at readback history
    constructor
    · constructor
      · intro active
        obtain ⟨_, actual, named, _⟩ := readback active
        refine ⟨active, ?_⟩
        have existsNamed : ∃ actual : AssociatedTopologicalReduction target.1.data epsilon
            (replay (chart (chart.symm initial))) tau.1,
            actual.lineParticleEquiv = Identity.equivFin := ⟨actual, named⟩
        rw [chart.apply_symm_apply initial] at existsNamed
        exact existsNamed
      · exact fun active => active.1
    · intro active
      exact (history active tau.1 le_rfl).symm
  have compare := Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    first second support (support ∩ replaySupport) good
    (by
      intro bad badNull
      have nullImage := volume_associatedReduction_physicalQuery_image_eq_zero
        (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1 tau.1 queryIn bad badNull
      apply measure_mono_null _ nullImage
      rintro output ⟨initial, ⟨inBad, active⟩, rfl⟩
      obtain ⟨actual⟩ := partialActual initial active
      refine ⟨partialTrajectory initial, actual, ?_, rfl⟩
      rw [partialZero]
      exact inBad)
    (by
      intro bad badNull
      have nullImage := volume_associatedReduction_physicalQuery_image_eq_zero
        (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1 tau.1 queryIn bad badNull
      apply measure_mono_null _ nullImage
      rintro output ⟨initial, ⟨inBad, _, actual, _⟩, rfl⟩
      refine ⟨replay initial, actual, ?_, rfl⟩
      rw [replayZero]
      exact inBad)
    (by
      intro output
      apply (finite_associatedReduction_physicalQuery_predecessors tau.1 tau.1 queryIn output).subset
      rintro initial ⟨atOutput, active⟩
      obtain ⟨actual⟩ := partialActual initial active
      exact ⟨partialTrajectory initial, actual, partialZero initial, atOutput⟩)
  filter_upwards [(canonicalInput_preserves target d).quasiMeasurePreserving.ae compare]
    with output comparison
  intro density
  let weighted := fun initial => indicator (chart.symm initial) * density (chart.symm initial)
  have firstWeight : support.indicator weighted = weighted := by
    funext initial
    by_cases active : initial ∈ support
    · exact Set.indicator_of_mem active weighted
    · have zero : indicator (chart.symm initial) = 0 := not_not.mp active
      simp only [Set.indicator_of_notMem active, weighted, zero, zero_mul]
  have secondWeight : (support ∩ replaySupport).indicator weighted = replaySupport.indicator weighted := by
    funext initial
    by_cases active : initial ∈ support
    · simp only [Set.indicator_apply, Set.mem_inter_iff, active, true_and]
      rfl
    · have zero : indicator (chart.symm initial) = 0 := not_not.mp active
      simp only [Set.indicator_apply, Set.mem_inter_iff, active, false_and,
        weighted, zero, zero_mul, ite_self]
  have compared := (comparison.1 weighted).2.2
  rw [firstWeight, secondWeight] at compared
  let fibers : {initial // trajectory initial tau.1 = chart output} ≃
      {initial // first initial = chart output} :=
    { toFun := fun initial => ⟨chart initial.1, by
        simpa only [first, partialTrajectory, MeasurableEquiv.symm_apply_apply] using initial.2⟩
      invFun := fun initial => ⟨chart.symm initial.1, initial.2⟩
      left_inv := fun initial => Subtype.ext (chart.symm_apply_apply initial.1)
      right_inv := fun initial => Subtype.ext (chart.apply_symm_apply initial.1) }
  have reindex := fibers.tsum_eq (fun initial => weighted initial.1)
  have sourceEq : (∑' initial : {initial // trajectory initial tau.1 = chart output},
      indicator initial.1 * density initial.1) =
      ∑' initial : {initial // first initial = chart output}, weighted initial.1 := by
    simpa only [fibers, Equiv.coe_fn_mk, weighted, MeasurableEquiv.symm_apply_apply] using reindex
  apply sourceEq.trans
  change (∑' initial : {initial // first initial = chart output}, weighted initial.1) =
    ∑' initial : {initial // replay initial (associatedTransportTime target.1.data tau.1) = chart output},
      replaySupport.indicator weighted initial.1
  rw [horizon]
  exact compared

/-- The same fiber readback for the EXISTING full truncated physical flow
of (5.7), on its literal `[N]` output carrier. The actual full-subset chart
identity is proved from Definition 5.1, so no source endpoint equality is
supplied and no alternate flow is defined. -/
theorem ae_definition510PhysicalCreatedFullFlow_originalUnsigned_fibers
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (boundary : Definition510Equation525PhysicalCreatedCarrierBoundary target) :
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let indicator := definition57ExactTruncatedMoleculeIndicator truncated
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target) boundary.toExactBoundary
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' initial : {initial // definition56TruncatedFullFlowMap truncated tau.1 initial = output},
          indicator initial.1 * density initial.1) =
        Section5OriginalUnsignedOperatorNaturality.originalUnsignedOperator
          boundary.clusters.globalDeletion Identity.equivFin hd positive tau
          (fun initial => indicator (chart.symm initial) * density (chart.symm initial))
          (chart output) := by
  dsimp only
  filter_upwards [ae_definition510PhysicalCreatedIndicator_originalUnsigned_fibers
    hd positive tau truncated target boundary] with output equality
  intro density
  let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
  let trajectory := definition57ExactMoleculePartialTrajectory truncated
    (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
    (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target)
  have matching (initial : Definition51FullConfiguration d N) :
      definition56TruncatedFullFlowMap truncated tau.1 initial = output ↔
        trajectory initial tau.1 = chart output := by
    constructor
    · intro equal
      exact (fullFlow_chart truncated target initial tau.1).symm.trans (congrArg chart equal)
    · intro equal
      apply chart.injective
      exact (fullFlow_chart truncated target initial tau.1).trans equal
  let fibers : {initial // definition56TruncatedFullFlowMap truncated tau.1 initial = output} ≃
      {initial // trajectory initial tau.1 = chart output} :=
    { toFun := fun initial => ⟨initial.1, (matching initial.1).mp initial.2⟩
      invFun := fun initial => ⟨initial.1, (matching initial.1).mpr initial.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (fibers.tsum_eq (fun initial => definition57ExactTruncatedMoleculeIndicator truncated
    (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target) boundary.toExactBoundary initial.1 *
      density initial.1)).trans (equality density)

end
end Boltzmann.HardSphere
