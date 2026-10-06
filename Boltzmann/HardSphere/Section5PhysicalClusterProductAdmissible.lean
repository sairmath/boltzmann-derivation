module

public import Boltzmann.HardSphere.Definition53DisjointReductionAtomTimesAE

/-!
# Actual admissibility of the physical cluster product

At almost every original physical input, arbitrary actual reductions of
all reconstructed C-clusters supply an admissible trajectory on the original
one-layer window. The trajectory is precisely the existing partial-flow
product already constructed on the original particle lines.

The original line partition reads every particle in its unique cluster.
Actual cluster reductions give all path regularity and finitely many
windowed discontinuities. The proved physical-input time separation excludes
a second cluster's discontinuity at any one cluster collision. Thus the
global path satisfies the exact two-particle discontinuity and outgoing
collision law. Global admissibility is a conclusion, not an extra premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

private def particlePartition :
    (Σ cluster : Definition57ExactCluster M.molecule,
      Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) ≃
        Fin M.molecule.data.incidence.lineCount :=
  (Equiv.sigmaCongrRight fun cluster =>
    Identity.equivFin.symm.trans (boundary.clusters.realizes cluster).lineEquiv).trans
      ((Equiv.sigmaFiberEquiv (definition57ExactClusterOfLine M.molecule)).trans Identity.equivFin)

private theorem product_read
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0)
    (cluster : Definition57ExactCluster M.molecule)
    (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
    definition57PhysicalClusterProductTrajectory M boundary truncated initial time
        (particlePartition M boundary ⟨cluster, particle⟩) =
      definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster)
        initial time particle := by
  change definition57PhysicalClusterProductTrajectory M boundary truncated initial time
      (Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv
        (Identity.equivFin.symm particle)).1) = _
  simpa only [Equiv.apply_symm_apply] using
    definition57PhysicalClusterProductTrajectory_cluster M boundary truncated initial time
      cluster (Identity.equivFin.symm particle)

/-- The genuine cluster partial-flow product is admissible on the ORIGINAL
associated window at ONE original physical-input AE set, for every family
of actual cluster reduction witnesses chosen afterwards. -/
theorem ae_definition57PhysicalClusterProduct_admissible
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (cluster : Definition57ExactCluster M.molecule) →
          Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial,
        AdmissibleTrajectoryOn epsilon
          (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
          (associatedReductionTimeWindow M.molecule.data tau) := by
  filter_upwards [ae_definition57PhysicalClusterProduct_cluster_atom_times_ne
    truncated M boundary hd hepsilon] with initial separated
  intro witnesses
  let product := definition57PhysicalClusterProductTrajectory M boundary truncated initial
  let clusterTrajectory := fun cluster =>
    definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial
  let partition := particlePartition M boundary
  have read (time : ℝ≥0) (cluster : Definition57ExactCluster M.molecule)
      (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
      product time (partition ⟨cluster, particle⟩) = clusterTrajectory cluster time particle :=
    product_read M boundary truncated initial time cluster particle
  have positionRead (cluster : Definition57ExactCluster M.molecule)
      (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
      trajectoryPosition product (partition ⟨cluster, particle⟩) =
        trajectoryPosition (clusterTrajectory cluster) particle := by
    funext time
    exact congrArg Boltzmann.position (read time cluster particle)
  have velocityRead (cluster : Definition57ExactCluster M.molecule)
      (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
      trajectoryVelocity product (partition ⟨cluster, particle⟩) =
        trajectoryVelocity (clusterTrajectory cluster) particle := by
    funext time
    exact congrArg Boltzmann.velocity (read time cluster particle)
  have localAdmissible (cluster : Definition57ExactCluster M.molecule) :
      AdmissibleTrajectoryOn epsilon (clusterTrajectory cluster) (Set.Icc 0 tau) := by
    simpa only [associatedReductionTimeWindow,
      (boundary.clusters.molecule cluster).associatedTransportTime_eq] using
      (witnesses cluster).reduction.trajectoryAdmissible
  have localEvent (cluster : Definition57ExactCluster M.molecule) (time : ℝ≥0)
      (inWindow : time ∈ Set.Icc 0 tau)
      (discontinuous : time ∈ velocityDiscontinuityTimes (clusterTrajectory cluster)) :
      ∃ atom : (boundary.clusters.molecule cluster).data.incidence.Atom,
        (witnesses cluster).reduction.events.eventTime atom = time := by
    have inAssociated : time ∈ Set.Icc 0
        (associatedTransportTime (boundary.clusters.molecule cluster).data tau) := by
      simpa only [(boundary.clusters.molecule cluster).associatedTransportTime_eq] using inWindow
    let event : CollisionOccurrenceOn epsilon (clusterTrajectory cluster)
        (associatedTransportTime (boundary.clusters.molecule cluster).data tau) :=
      ⟨time, inAssociated, (localAdmissible cluster).collisionLaw inWindow discontinuous⟩
    obtain ⟨atom, atomEq⟩ := (witnesses cluster).reduction.events.collisionEquiv.surjective event
    exact ⟨atom.1, ((witnesses cluster).reduction.events.collision_time atom).trans
      (congrArg CollisionOccurrenceOn.time atomEq)⟩
  have discontinuous_iff (cluster : Definition57ExactCluster M.molecule)
      (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) (time : ℝ≥0) :
      VelocityDiscontinuousAt product (partition ⟨cluster, particle⟩) time ↔
        VelocityDiscontinuousAt (clusterTrajectory cluster) particle time := by
    simp only [VelocityDiscontinuousAt, VelocityContinuousAt, velocityRead]
  have window : associatedReductionTimeWindow M.molecule.data tau = Set.Icc 0 tau := by
    simp only [associatedReductionTimeWindow, associatedTransportTime, associatedLayerCount,
      M.lowestLayer_eq, M.highestLayer_eq, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  rw [window]
  change AdmissibleTrajectoryOn epsilon product (Set.Icc 0 tau)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro particle
    obtain ⟨⟨cluster, localParticle⟩, rfl⟩ := partition.surjective particle
    simpa only [PiecewiseAffineParticleOn, ParticleFreeFlightOn,
      positionRead, velocityRead] using
      (localAdmissible cluster).piecewiseAffine localParticle
  · intro particle
    obtain ⟨⟨cluster, localParticle⟩, rfl⟩ := partition.surjective particle
    simpa only [positionRead] using
      (localAdmissible cluster).positionContinuous localParticle
  · intro particle time inWindow
    obtain ⟨⟨cluster, localParticle⟩, rfl⟩ := partition.surjective particle
    simpa only [velocityRead] using
      (localAdmissible cluster).velocityLeftContinuous localParticle time inWindow
  · have finiteTimes := Set.finite_range (fun atom :
        Σ cluster : Definition57ExactCluster M.molecule,
          (boundary.clusters.molecule cluster).data.incidence.Atom =>
        (witnesses atom.1).reduction.events.eventTime atom.2)
    apply (finiteTimes.subset ?_).isDiscrete
    rintro time ⟨⟨particle, discontinuous⟩, inWindow⟩
    obtain ⟨⟨cluster, localParticle⟩, rfl⟩ := partition.surjective particle
    obtain ⟨atom, atomEq⟩ := localEvent cluster time inWindow
      ⟨localParticle, (discontinuous_iff cluster localParticle time).mp discontinuous⟩
    exact ⟨⟨cluster, atom⟩, atomEq⟩
  · intro time inWindow discontinuous
    obtain ⟨particle, discontinuous⟩ := discontinuous
    obtain ⟨⟨cluster, localParticle⟩, rfl⟩ := partition.surjective particle
    have localDiscontinuous := (discontinuous_iff cluster localParticle time).mp discontinuous
    obtain ⟨first, second, normal, collision⟩ :=
      (localAdmissible cluster).collisionLaw inWindow ⟨localParticle, localDiscontinuous⟩
    obtain ⟨atom, atomEq⟩ := localEvent cluster time inWindow ⟨localParticle, localDiscontinuous⟩
    have firstDisc := (discontinuous_iff cluster first time).mpr collision.discontinuities.first
    have secondDisc := (discontinuous_iff cluster second time).mpr collision.discontinuities.second
    have distinct : partition ⟨cluster, first⟩ ≠ partition ⟨cluster, second⟩ := by
      intro same
      exact collision.discontinuities.distinct (eq_of_heq (Sigma.mk.inj (partition.injective same)).2)
    refine ⟨partition ⟨cluster, first⟩, partition ⟨cluster, second⟩, normal, ?_⟩
    refine ⟨?_, ⟨distinct, firstDisc, secondDisc, ?_⟩, ?_⟩
    · exact ⟨distinct, by simpa only [read] using collision.precollisional.2⟩
    · intro other
      constructor
      · intro otherDisc
        obtain ⟨⟨otherCluster, otherParticle⟩, rfl⟩ := partition.surjective other
        have otherLocal := (discontinuous_iff otherCluster otherParticle time).mp otherDisc
        by_cases same : otherCluster = cluster
        · subst otherCluster
          rcases (collision.discontinuities.only otherParticle).mp otherLocal with equal | equal
          · exact Or.inl (congrArg (fun p => partition ⟨cluster, p⟩) equal)
          · exact Or.inr (congrArg (fun p => partition ⟨cluster, p⟩) equal)
        · obtain ⟨otherAtom, otherEq⟩ := localEvent otherCluster time inWindow
            ⟨otherParticle, otherLocal⟩
          exact False.elim (separated otherCluster cluster same
            (witnesses otherCluster) (witnesses cluster) otherAtom atom (otherEq.trans atomEq.symm))
      · rintro (rfl | rfl)
        · exact firstDisc
        · exact secondDisc
    · simpa only [HasOutgoingPhasePairAt, read] using collision.outgoing

/-- The actual first indicator factor of (5.10) supplies the cluster
reductions, so global admissibility requires no new witness or certificate
in addition to the original cluster events. -/
theorem ae_definition57PhysicalClusterProduct_admissible_of_cluster_events
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (∀ cluster : Definition57ExactCluster M.molecule,
        Definition53TruncatedMoleculeEvent truncated (boundary.clusters.molecule cluster) initial) →
      AdmissibleTrajectoryOn epsilon
        (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
        (associatedReductionTimeWindow M.molecule.data tau) := by
  filter_upwards [ae_definition57PhysicalClusterProduct_admissible M boundary
    truncated hd hepsilon] with initial good
  intro events
  exact good (fun cluster => Classical.choice (events cluster))

end

end Boltzmann.HardSphere
