import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceOperator
import Boltzmann.HardSphere.Section5AllOReplayReduction
import Boltzmann.HardSphere.Section5OriginalAllOReplayNaturality
import Boltzmann.Molecule.Section5ActualAllOLayerReplay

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
    simp only [definition57PropositionIndicator, if_neg absent, mul_zero]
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

end
end Boltzmann.HardSphere
