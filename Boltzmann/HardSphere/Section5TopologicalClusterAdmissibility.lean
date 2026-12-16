module

public import Boltzmann.HardSphere.Section5ActualAEClusterSupport
public import Boltzmann.HardSphere.Section5ActualAETopologicalEvent

/-!
# Actual body-event cluster admissibility

This generalizes exactly the reduction-and-label consumers of the frozen
strong-event support module. The physical product definition is reused.
Only the genuine topological reduction and its actual particle reader are
needed for independent event times and the product collision law; no
ungated no-precollision clause is present or inferred.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

abbrev ActualMoleculeWitness {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (M : Definition53OneLayerCMolecule N ell) (initial : Definition51FullConfiguration d N) :=
  TopologicalMoleculeWitness (epsilon := epsilon) tau M
    (moleculePartialTrajectory hd positive Lambda Gamma M initial)

private theorem lineParticle_eq
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {M : Definition53OneLayerCMolecule N ell}
    {gamma : RawTrajectory d M.data.incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau M gamma)
    (line : M.data.incidence.Line) :
    witness.reduction.lineParticle line = Identity.equivFin line :=
  DFunLike.congr_fun witness.lineParticleEquiv_eq line

/-- Every supported actual reduction has its complete original bottom tuple
at the fixed physical initial chart; no bottom-phase equality is assumed. -/
theorem actualWitness_bottomPhases_eq
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {M : Definition53OneLayerCMolecule N ell}
    {initial : Definition51FullConfiguration d N}
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau M initial) :
    definition73BottomEndPhaseRestriction witness.reduction.absoluteClockEdgePhase =
      definition53PhysicalInitialBottomMeasurableEquiv d M witness.reduction.realClockOrigin
        (definition51RestrictConfiguration M.particleSet initial) := by
  funext bottom
  obtain ⟨line, hline⟩ := M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.surjective bottom
  change M.wellFormed.lineEndWellFormed.bottomEndOf line = bottom at hline
  rw [← hline, definition53PhysicalInitialBottomMeasurableEquiv_bottomEndOf]
  change witness.reduction.absoluteClockEdgePhase
      (witness.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1 = _
  rw [witness.reduction.absoluteClockEdgePhase_bottomEndOf_eq_initial, lineParticle_eq witness]
  exact congrArg (Kinetic.freeTransport (-witness.reduction.realClockOrigin))
    (moleculePartialTrajectory_zero_line hd positive Lambda Gamma M initial line)

/-- ONE original physical-input AE set separates all original atom times
of BOTH arbitrary actual reduction witnesses on a genuine disjoint pair. -/
theorem ae_disjointWitnesses_atom_times_ne
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell)
    :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (firstWitness : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.first initial)
        (secondWitness : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.second initial)
        (firstAtom : molecules.first.data.incidence.Atom)
        (secondAtom : molecules.second.data.incidence.Atom),
        firstWitness.reduction.events.eventTime firstAtom ≠
          secondWitness.reduction.events.eventTime secondAtom := by
  let firstSchedule := molecules.first.wellFormed.parentAcyclic.definition73AtomLinearization
  let secondSchedule := molecules.second.wellFormed.parentAcyclic.definition73AtomLinearization
  let firstPresentations := molecules.first.wellFormed.definition73AtomBranchPresentationFamily
  let secondPresentations := molecules.second.wellFormed.definition73AtomBranchPresentationFamily
  let firstOrigin : ℝ := ((molecules.first.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  let secondOrigin : ℝ := ((molecules.second.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  have bottomGood := ae_definition73IndependentRegularStates_all_atom_times_ne
    firstSchedule secondSchedule
    molecules.first.wellFormed.linePathWellFormed
    molecules.second.wellFormed.linePathWellFormed
    firstPresentations secondPresentations (by omega : 0 < d) positive
  have physicalGood := ae_definition53DisjointPhysicalInitialBottom_of_ae
    molecules firstOrigin secondOrigin bottomGood
  filter_upwards [physicalGood] with initial good
  intro firstWitness secondWitness firstAtom secondAtom same
  have firstBoundary := actualWitness_bottomPhases_eq hd positive firstWitness
  have secondBoundary := actualWitness_bottomPhases_eq hd positive secondWitness
  have different := good
    (firstWitness.reduction.absoluteClockEdgePhase, firstWitness.reduction.absoluteClockAtomTimes)
    (secondWitness.reduction.absoluteClockEdgePhase, secondWitness.reduction.absoluteClockAtomTimes)
    firstBoundary secondBoundary
    (firstWitness.reduction.absoluteClock_regularContact_of_isCMolecule
      firstPresentations molecules.first.isCMolecule)
    (secondWitness.reduction.absoluteClock_regularContact_of_isCMolecule
      secondPresentations molecules.second.isCMolecule)
    firstAtom secondAtom
  apply different
  simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes,
    AssociatedTopologicalReduction.realClockOrigin, molecules.first.lowestLayer_eq,
    molecules.second.lowestLayer_eq, same]

/-- One original full-input exceptional set works for ALL distinct actual
clusters, arbitrary actual reduction witnesses and their original C-atoms. -/
private theorem ae_cluster_atom_times_ne
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (first second : Definition57ExactCluster M.molecule), first ≠ second →
        ∀ (firstWitness : ActualMoleculeWitness hd positive Lambda Gamma tau
            (boundary.clusters.molecule first) initial)
          (secondWitness : ActualMoleculeWitness hd positive Lambda Gamma tau
            (boundary.clusters.molecule second) initial)
          (firstAtom : (boundary.clusters.molecule first).data.incidence.Atom)
          (secondAtom : (boundary.clusters.molecule second).data.incidence.Atom),
          firstWitness.reduction.events.eventTime firstAtom ≠
            secondWitness.reduction.events.eventTime secondAtom := by
  rw [ae_all_iff]
  intro first
  rw [ae_all_iff]
  intro second
  by_cases different : first = second
  · exact Filter.Eventually.of_forall (fun _ h => (h different).elim)
  have disjoint : Disjoint (boundary.clusters.molecule first).particleSet
      (boundary.clusters.molecule second).particleSet := by
    have disjoint := (definition57PhysicalClusterSubsets M boundary).pairwise_disjoint
      (Fintype.equivFin _ first) (Fintype.equivFin _ second)
      (fun same => different ((Fintype.equivFin _).injective same))
    simpa only [definition57PhysicalClusterSubsets, Equiv.symm_apply_apply] using disjoint
  let pair : Definition53DisjointMoleculePair N ell :=
    ⟨boundary.clusters.molecule first, boundary.clusters.molecule second, disjoint⟩
  filter_upwards [ae_disjointWitnesses_atom_times_ne hd positive pair] with initial good
  intro _
  exact good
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
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0)
    (cluster : Definition57ExactCluster M.molecule)
    (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
    physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial time
        (particlePartition M boundary ⟨cluster, particle⟩) =
      moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster)
        initial time particle := by
  change physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial time
      (Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv
        (Identity.equivFin.symm particle)).1) = _
  simpa only [Equiv.apply_symm_apply] using
    physicalClusterProductTrajectory_cluster M boundary hd positive Lambda Gamma initial time
      cluster (Identity.equivFin.symm particle)

/-- The genuine cluster partial-flow product is admissible on the ORIGINAL
associated window at ONE original physical-input AE set, for every family
of actual cluster reduction witnesses chosen afterwards. -/
theorem ae_physicalClusterProduct_admissible
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (tau : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial,
        AdmissibleTrajectoryOn epsilon
          (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
          (associatedReductionTimeWindow M.molecule.data tau) := by
  filter_upwards [ae_cluster_atom_times_ne hd positive M boundary] with initial separated
  intro witnesses
  let product := physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial
  let clusterTrajectory := fun cluster =>
    moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial
  let partition := particlePartition M boundary
  have read (time : ℝ≥0) (cluster : Definition57ExactCluster M.molecule)
      (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
      product time (partition ⟨cluster, particle⟩) = clusterTrajectory cluster time particle :=
    product_read M boundary hd positive Lambda Gamma initial time cluster particle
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


end
end Boltzmann.HardSphere.Section5ActualAE.Topological
