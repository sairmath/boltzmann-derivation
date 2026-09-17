import Boltzmann.HardSphere.AlexanderPrescribedObservationReduction

/-!
# Actual fixed-grid Definition 3.8 C-reduction candidates

At the unchanged terminal `ell * tau`, the existing prescribed final
window is exactly the ordinary closed physical layer window. Thus a
constructed positive-band prescribed reduction gives an actual EXISTING
`TopologicalReduction` and `CMoleculeReductionCandidate`, with no changed
carrier, terminal convention, trajectory or layer duration.

The source atom-core realization is retained. This proves existence for
the concrete parsed prescribed dynamics on positive layer counts; it does
not prove uniqueness of all completions, the zero-layer alternative, or
identification with the old unresolved governing-rule oracle.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule

/-- At the original fixed grid horizon the prescribed and ordinary layer
windows agree literally, including both endpoints of the final layer. -/
theorem alexander_prescribedWindow_at_gridHorizon (data : MoleculeData) (tau : ℝ≥0)
    (layer : AtomLayer data.layers.bounds) :
    prescribedLayerTimeWindow data tau (reductionHorizon data tau) layer = layerTimeWindow tau layer := by
  unfold prescribedLayerTimeWindow
  split_ifs with earlier
  · rfl
  · have final : layer.1 = data.layers.bounds.ellHi :=
      le_antisymm layer.le_upper (le_of_not_gt earlier)
    simp only [layerTimeWindow, reductionHorizon, final]

/-- Reuse every genuine physical field of the existing prescribed
certificate at the same fixed terminal, obtaining Definition 3.8 itself. -/
def PrescribedTopologicalReduction.alexander_at_gridHorizon
    {d N : ℕ} {data : MoleculeData} {ε : ℝ} {γ : Boltzmann.HardSphere.RawTrajectory d N}
    {tau : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data ε γ tau (reductionHorizon data tau)) :
    TopologicalReduction data ε γ tau where
  dimension_at_least_two := reduction.dimension_at_least_two
  firstLayer_eq_one := reduction.firstLayer_eq_one
  epsilon_pos := reduction.epsilon_pos
  tau_pos := reduction.tau_pos
  moleculeWellFormed := reduction.moleculeWellFormed
  trajectoryAdmissible := reduction.trajectoryAdmissible
  segmentPieceEquiv := reduction.segmentPieceEquiv
  events :=
    { eventTime := reduction.events.eventTime
      collisionEquiv := reduction.events.collisionEquiv
      overlapEmbedding := reduction.events.overlapEmbedding
      collision_time := reduction.events.collision_time
      overlap_time := reduction.events.overlap_time }
  collision_incidence := reduction.collision_incidence
  overlap_incidence := reduction.overlap_incidence
  parent_time_order := reduction.parent_time_order
  sameLine_sameParticle := reduction.sameLine_sameParticle
  layer_time := fun atom => by
    rw [← alexander_prescribedWindow_at_gridHorizon data tau]
    exact reduction.layer_time atom

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix

/-- The genuine concrete prescribed dynamics constructs an EXISTING
fixed-layer C-reduction candidate with literal retained incidence and a
complete source atom-core realization. No reduction is assumed as input. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_fixedLayerCandidate
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (ell : ℕ) (positive : 1 ≤ ell)
    (tau : ℝ≥0) (duration : 0 < tau) :
    ∃ (completed : AtomSubmolecule data)
        (candidate : CMoleculeReductionCandidate d data.incidence.lineCount ell ε certificate.trajectory tau),
      candidate.data.incidence = incidence data completed ∧
      Nonempty (AtomSubmoleculeRealization data candidate.data completed) := by
  have band : InPrescribedLayerBand ell tau ((ell : ℝ≥0) * tau) := by
    refine ⟨le_rfl, mul_le_mul_of_nonneg_right ?_ zero_le⟩
    exact_mod_cast Nat.le_succ ell
  obtain ⟨S, word, completed, actual, parsed, _after, isC, realization, ⟨reduction⟩⟩ :=
    certificate.parsedPrescribed_exists_observationReduction source ell positive tau
      ((ell : ℝ≥0) * tau) duration band
  let candidate : CMoleculeReductionCandidate d data.incidence.lineCount ell ε certificate.trajectory tau :=
    { data := observationMolecule actual parsed source ell positive tau
      highestLayer_eq := rfl
      isCMolecule := isC
      reduction := reduction.alexander_at_gridHorizon }
  exact ⟨completed, candidate, rfl, realization⟩

end Boltzmann.HardSphere
