module

public import Boltzmann.HardSphere.Section5ActualAEPartialDynamics
public import Boltzmann.HardSphere.Definition53DisjointReductionAtomTimesAE
public import Boltzmann.HardSphere.Definition317ActualGeometricDynamics
public import Boltzmann.Molecule.AllODeletionRetainedCAtomCoordinates

/-!
# Actual AE subset dynamics on the original cluster-event support

The source here is the literal first factor of (5.10), evaluated on the
actual AE subset representatives. Nonzero support supplies each original
Definition 5.3 reduction witness, including ungated Footnote 7. Independent
physical bottom coordinates give one original-input conull set before all
witness choices. They separate cluster event times and establish actual
product admissibility and the collision implications required by the
geometric source bridge. Nothing asserts that arbitrary truncated initial
states satisfy these molecule events or that they form a (5.2) partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- The original witness on this actual molecule trajectory. This is only
an abbreviation of the trajectory-parameterized Definition 5.3 witness. -/
abbrev ActualMoleculeWitness {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (M : Definition53OneLayerCMolecule N ell) (initial : Definition51FullConfiguration d N) :=
  MoleculeReductionWitness (epsilon := epsilon) tau M
    (moleculePartialTrajectory hd positive Lambda Gamma M initial)

/-- Original particle-line agreement fixes the reduction's line chart. -/
theorem MoleculeReductionWitness.lineParticle_eq
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {M : Definition53OneLayerCMolecule N ell}
    {gamma : RawTrajectory d M.data.incidence.lineCount}
    (witness : MoleculeReductionWitness (epsilon := epsilon) tau M gamma)
    (line : M.data.incidence.Line) :
    witness.reduction.lineParticle line = Identity.equivFin line := by
  have hparticle := witness.particleLines
    (M.wellFormed.lineEndWellFormed.bottomEndOf line).1
  change witness.reduction.lineParticle line =
    M.edgeParticle (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 at hparticle
  simpa only [Definition53OneLayerCMolecule.edgeParticle,
    M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] using hparticle

/-- The actual molecule chart reads the literal initial particle label. -/
theorem moleculePartialTrajectory_zero_line
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (M : Definition53OneLayerCMolecule N ell)
    (initial : Definition51FullConfiguration d N) (line : M.data.incidence.Line) :
    moleculePartialTrajectory hd positive Lambda Gamma M initial 0 (Identity.equivFin line) =
      initial (M.particleLabel line) := by
  rw [moleculePartialTrajectory_zero]
  change definition51SubsetConfigurationEquiv d M.particleSet
      (definition51RestrictConfiguration M.particleSet initial)
      (M.lineToSubsetIndexEquiv (Identity.equivFin line)) = _
  simp only [Definition53OneLayerCMolecule.lineToSubsetIndexEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  change definition51RestrictConfiguration M.particleSet initial
      ((Fintype.equivFin (Definition51SubsetLabel M.particleSet)).symm
        ((Fintype.equivFin (Definition51SubsetLabel M.particleSet))
          (M.lineLabelEquiv line))) = _
  rw [Equiv.symm_apply_apply]
  rfl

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
  rw [witness.reduction.absoluteClockEdgePhase_bottomEndOf_eq_initial, witness.lineParticle_eq]
  exact congrArg (Kinetic.freeTransport (-witness.reduction.realClockOrigin))
    (moleculePartialTrajectory_zero_line hd positive Lambda Gamma M initial line)

/-- Ungated Footnote 7 in the literal event witness supplies a genuine
collision. This is not inferred from an arbitrary truncated certificate. -/
theorem MoleculeReductionWitness.collision_of_precollision
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {M : Definition53OneLayerCMolecule N ell} {gamma : RawTrajectory d M.data.incidence.lineCount}
    (witness : MoleculeReductionWitness (epsilon := epsilon) tau M gamma)
    (query : ℝ≥0) (bounded : query ≤ tau)
    (pair : DistinctParticlePair M.data.incidence.lineCount)
    (precollision : ParticlePairPrecollisionalAt epsilon
      gamma query pair) :
    ParticlePairCollisionAt epsilon
      gamma query pair := by
  obtain ⟨atom, first, second, firstIncidence, secondIncidence, clock, pairEq⟩ :=
    witness.noUnexpectedPrecollisions query pair ⟨zero_le, bounded⟩ precollision
  have firstTouch := (witness.reduction.collision_incidence atom first .bottom firstIncidence).2
  have secondTouch := (witness.reduction.collision_incidence atom second .bottom secondIncidence).2
  rw [← witness.reduction.events.collision_time atom, clock] at firstTouch secondTouch
  obtain ⟨firstPartner, normal, firstCollision⟩ := firstTouch
  obtain ⟨secondPartner, secondNormal, secondCollision⟩ := secondTouch
  have different : (witness.reduction.segmentPieceEquiv first).1.particle ≠
      (witness.reduction.segmentPieceEquiv second).1.particle := by
    intro same
    apply pair.2
    rw [pairEq, same]
    exact Sym2.mk_isDiag_iff.mpr rfl
  rcases firstCollision.eq_or_swap secondCollision with same | swapped
  · exact False.elim (different same.1)
  · refine ⟨_, _, normal, pairEq, ?_⟩
    simpa only [swapped.2] using firstCollision

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

/-- The literal product of the reconstructed clusters' ACTUAL partial
flows, read on the original molecule's particle lines. No governing-rule
or reduction witness is inserted into the definition. -/
def physicalClusterProductTrajectory
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (initial : Definition51FullConfiguration d N) : RawTrajectory d M.molecule.data.incidence.lineCount :=
  fun time particle => ambientComposedPartialFlowMap hd positive Lambda Gamma
    (definition57PhysicalClusterSubsets M boundary) time initial
    (boundary.ambient.lineLabelEquiv (Identity.equivFin.symm particle)).1

private theorem cluster_physical_label
    (cluster : Definition57ExactCluster M.molecule)
    (line : (boundary.clusters.molecule cluster).data.incidence.Line) :
    (boundary.ambient.lineLabelEquiv ((boundary.clusters.realizes cluster).lineEquiv line).1).1 =
      (boundary.clusters.molecule cluster).particleLabel line := by
  apply Subtype.ext
  exact (boundary.ambient.label_eq _).trans ((boundary.clusters.realizes cluster).label_eq line).symm

/-- Every original reconstructed cluster is read back at ALL times from
the same actual product trajectory, with its actual source line embedding. -/
theorem physicalClusterProductTrajectory_cluster
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0)
    (cluster : Definition57ExactCluster M.molecule)
    (line : (boundary.clusters.molecule cluster).data.incidence.Line) :
    physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial time
        (Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv line).1) =
      moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster)
        initial time (Identity.equivFin line) := by
  obtain ⟨index, rfl⟩ := (Fintype.equivFin (Definition57ExactCluster M.molecule)).symm.surjective cluster
  let cluster := (Fintype.equivFin (Definition57ExactCluster M.molecule)).symm index
  unfold physicalClusterProductTrajectory
  rw [Equiv.symm_apply_apply, cluster_physical_label]
  have member : (boundary.clusters.molecule cluster).particleLabel line ∈
      (definition57PhysicalClusterSubsets M boundary).subset index :=
    (boundary.clusters.molecule cluster).particleLabel_mem line
  rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma _ _ _ index _ member]
  change _ = subsetRawTrajectory hd positive Lambda Gamma
    (boundary.clusters.molecule cluster).particleSet
    (definition51RestrictConfiguration (boundary.clusters.molecule cluster).particleSet initial)
    time ((Fintype.equivFin _) ((boundary.clusters.molecule cluster).lineLabelEquiv
      (Identity.equivFin.symm (Identity.equivFin line))))
  rw [Equiv.symm_apply_apply]
  rfl

/-- The product starts at the original physical input on EVERY source
line, including empty lines. This uses the actual ambient labeling. -/
theorem physicalClusterProductTrajectory_zero
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (initial : Definition51FullConfiguration d N)
    (line : M.molecule.data.incidence.Line) :
    physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial 0
        (Identity.equivFin line) = initial (boundary.ambient.lineLabelEquiv line).1 := by
  unfold physicalClusterProductTrajectory
  rw [ambientComposedPartialFlowMap_zero, Equiv.symm_apply_apply]

/-- ONE original physical-input AE set separates all original atom times
of BOTH arbitrary actual reduction witnesses on a genuine disjoint pair. -/
private theorem ae_disjointWitnesses_atom_times_ne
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

private theorem lift_pair_collision
    {d n m : ℕ} {epsilon : ℝ} {localTrajectory : RawTrajectory d n}
    {product : RawTrajectory d m} (embedding : Fin n → Fin m)
    (injective : Function.Injective embedding)
    (read : ∀ time particle, product time (embedding particle) = localTrajectory time particle)
    {horizon query : ℝ≥0}
    (admissible : AdmissibleTrajectoryOn epsilon product (Set.Icc 0 horizon))
    (bounded : query ≤ horizon) {first second : Fin n} {normal : Velocity d}
    (collision : CollisionAtPair epsilon localTrajectory query first second normal) :
    ∃ omega : Velocity d, CollisionAtPair epsilon product query
      (embedding first) (embedding second) omega := by
  have velocityRead (particle : Fin n) :
      trajectoryVelocity product (embedding particle) = trajectoryVelocity localTrajectory particle := by
    funext time
    exact congrArg Boltzmann.velocity (read time particle)
  have firstDisc : VelocityDiscontinuousAt product (embedding first) query := by
    simpa only [VelocityDiscontinuousAt, VelocityContinuousAt, velocityRead] using
      collision.discontinuities.first
  have secondDisc : VelocityDiscontinuousAt product (embedding second) query := by
    simpa only [VelocityDiscontinuousAt, VelocityContinuousAt, velocityRead] using
      collision.discontinuities.second
  have different := injective.ne collision.discontinuities.distinct
  obtain ⟨actualFirst, actualSecond, omega, actual⟩ :=
    admissible.collisionLaw ⟨zero_le, bounded⟩ ⟨embedding first, firstDisc⟩
  rcases (actual.discontinuities.only (embedding first)).mp firstDisc with firstEq | firstEq <;>
    rcases (actual.discontinuities.only (embedding second)).mp secondDisc with secondEq | secondEq
  · exact False.elim (different (firstEq.trans secondEq.symm))
  · exact ⟨omega, by simpa only [firstEq, secondEq] using actual⟩
  · exact ⟨-omega, by simpa only [firstEq, secondEq] using actual.swap⟩
  · exact False.elim (different (firstEq.trans secondEq.symm))

/-- ONE original physical-input AE precedes every actual family of source
cluster witnesses and every same-cluster pair. Footnote 7 yields a genuine
product collision whenever that physical pair is precollisional, including
both endpoints of the original one-layer window. -/
theorem ae_physicalClusterProduct_collision_of_cluster_precollision
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial,
        ∀ (cluster : Definition57ExactCluster M.molecule)
          (first second : (boundary.clusters.molecule cluster).data.incidence.Line)
          (query : ℝ≥0) (pair : DistinctParticlePair M.molecule.data.incidence.lineCount),
          query ≤ tau →
          pair.1 = Sym2.mk
            (Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv first).1)
            (Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv second).1) →
          ParticlePairPrecollisionalAt epsilon
            (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) query pair →
          ParticlePairCollisionAt epsilon
            (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) query pair := by
  filter_upwards [ae_physicalClusterProduct_admissible M boundary hd positive Lambda Gamma tau]
    with initial productAdmissible
  intro witnesses cluster first second query pair bounded pairEq precollision
  let localTrajectory := moleculePartialTrajectory hd positive Lambda Gamma
    (boundary.clusters.molecule cluster) initial
  let product := physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial
  let embedding : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount →
      Fin M.molecule.data.incidence.lineCount := fun particle =>
    Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv (Identity.equivFin.symm particle)).1
  have injective : Function.Injective embedding := by
    intro firstParticle secondParticle same
    apply Identity.equivFin.symm.injective
    apply (boundary.clusters.realizes cluster).lineEquiv.injective
    apply Subtype.ext
    exact Identity.equivFin.injective same
  have read (time : ℝ≥0) (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
      product time (embedding particle) = localTrajectory time particle := by
    simpa only [Equiv.apply_symm_apply] using
      physicalClusterProductTrajectory_cluster M boundary hd positive Lambda Gamma initial time
        cluster (Identity.equivFin.symm particle)
  have different : Identity.equivFin first ≠ Identity.equivFin second := by
    intro same
    have equal : first = second := Identity.equivFin.injective same
    apply pair.2
    rw [pairEq, equal]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have mappedPair : pair.1 = Sym2.mk (embedding (Identity.equivFin first))
      (embedding (Identity.equivFin second)) := by
    simpa only [embedding, Equiv.symm_apply_apply] using pairEq
  have productDifferent := injective.ne different
  have displayedPair : pair = distinctParticlePair (embedding (Identity.equivFin first))
      (embedding (Identity.equivFin second)) productDifferent := Subtype.ext mappedPair
  rw [displayedPair] at precollision
  obtain ⟨normal, contact⟩ :=
    (particlePairPrecollisionalAt_distinctParticlePair_iff productDifferent).mp precollision
  have localPre : PrecollisionalAt epsilon localTrajectory query
      (Identity.equivFin first) (Identity.equivFin second) normal :=
    ⟨different, by
      have actual := contact.2
      change PrecollisionalAtNormal epsilon (product query (embedding (Identity.equivFin first)))
        (product query (embedding (Identity.equivFin second))) normal at actual
      rw [read, read] at actual
      exact actual⟩
  have localCollision := (witnesses cluster).collision_of_precollision query bounded
    (distinctParticlePair _ _ different) ⟨_, _, normal, rfl, localPre⟩
  obtain ⟨collisionNormal, localCollision⟩ :=
    (particlePairCollisionAt_distinctParticlePair_iff different).mp localCollision
  have horizon : associatedTransportTime M.molecule.data tau = tau := by
    simp only [associatedTransportTime, associatedLayerCount, M.lowestLayer_eq,
      M.highestLayer_eq, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  have admissible : AdmissibleTrajectoryOn epsilon product (Set.Icc 0 tau) := by
    simpa only [associatedReductionTimeWindow, horizon] using productAdmissible witnesses
  obtain ⟨actualNormal, actual⟩ := lift_pair_collision embedding injective read admissible bounded localCollision
  exact ⟨_, _, actualNormal, mappedPair, actual⟩

private theorem same_cluster_of_cAtom_lines
    (atom : M.molecule.data.incidence.CAtom)
    {first second : M.molecule.data.incidence.Line}
    (firstOn : M.molecule.data.incidence.AtomOnLine atom.1 first)
    (secondOn : M.molecule.data.incidence.AtomOnLine atom.1 second) :
    definition57ExactClusterOfLine M.molecule first =
      definition57ExactClusterOfLine M.molecule second := by
  obtain ⟨firstPort, firstAtom, firstOwner⟩ := firstOn
  obtain ⟨secondPort, secondAtom, secondOwner⟩ := secondOn
  have firstIncidence : M.molecule.data.incidence.EdgeAtAtomOnSide atom.1
      (M.molecule.data.incidence.portSide firstPort) (M.molecule.data.incidence.portEdge firstPort) := by
    rw [M.molecule.data.incidence.edgeAtAtomOnSide_iff]
    exact ⟨firstPort, firstAtom, rfl, rfl⟩
  have secondIncidence : M.molecule.data.incidence.EdgeAtAtomOnSide atom.1
      (M.molecule.data.incidence.portSide secondPort) (M.molecule.data.incidence.portEdge secondPort) := by
    rw [M.molecule.data.incidence.edgeAtAtomOnSide_iff]
    exact ⟨secondPort, secondAtom, rfl, rfl⟩
  have connected : M.molecule.data.incidence.SameDeletedCluster
      (M.molecule.data.incidence.portEdge firstPort) (M.molecule.data.incidence.portEdge secondPort) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨atom.1, _, _, atom.2, firstIncidence, secondIncidence⟩)
  exact (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M.molecule first _ firstOwner).symm.trans
    (((M.molecule.data.incidence.deletedClusterOfEdge_eq_iff _ _).mpr connected).trans
      (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M.molecule second _ secondOwner))

/-- The reverse local law needed by the physical source: an accepted
geometric C-pair belongs to one ORIGINAL cluster, where the EXISTING
Footnote-7 source witness makes every actual precollision a collision.
No identification or uniqueness of the arbitrary relative embedding is
needed. The history may be any admissible one; the precollision and the
resulting collision concern the same actual source product. -/
theorem ae_physicalClusterProduct_collision_of_geometric_enabled
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau.1 (boundary.clusters.molecule cluster) initial,
        ∀ (query : ℝ≥0) (history : AdmissibleHistory d M.molecule.data.incidence.lineCount epsilon query)
          (pair : DistinctParticlePair M.molecule.data.incidence.lineCount),
          query ≤ tau.1 →
          ParticlePairPrecollisionalAt epsilon
            (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) query pair →
          Definition317ActualGeometricDynamics.allOGeometricGoverning
            boundary.clusters.globalDeletion Identity.equivFin tau query history pair = true →
          ParticlePairCollisionAt epsilon
            (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) query pair := by
  filter_upwards [ae_physicalClusterProduct_collision_of_cluster_precollision
      M boundary hd positive Lambda Gamma tau.1] with initial collide
  intro witnesses query history pair bounded precollision enabled
  obtain ⟨completed, _prefixGeometry, atom, ready, pairIntersects⟩ :=
    (Definition317ActualGeometricDynamics.allOGeometricGoverning_eq_true_iff
      boundary.clusters.globalDeletion Identity.equivFin tau query history pair).mp enabled
  let originalAtom : M.molecule.data.incidence.CAtom :=
    boundary.clusters.globalDeletion.deletion.cAtomEquiv.symm ⟨atom, ready.1⟩
  have originalIntersects : NormalizedParticlePairIntersectsAtAtom M.molecule.data
      Identity.equivFin pair originalAtom.1 := by
    apply (boundary.clusters.globalDeletion.deletion.normalizedParticlePairIntersectsAt_cAtomEquiv_iff
      Identity.equivFin pair originalAtom).mp
    simpa only [originalAtom, Equiv.apply_symm_apply] using pairIntersects
  obtain ⟨first, second, pairEq, firstOn, secondOn⟩ := originalIntersects
  let cluster := definition57ExactClusterOfLine M.molecule first
  have secondIn : definition57ExactClusterOfLine M.molecule second = cluster :=
    (same_cluster_of_cAtom_lines M originalAtom firstOn secondOn).symm
  let localFirst := (boundary.clusters.realizes cluster).lineEquiv.symm ⟨first, rfl⟩
  let localSecond := (boundary.clusters.realizes cluster).lineEquiv.symm ⟨second, secondIn⟩
  apply collide witnesses cluster localFirst localSecond query pair bounded
  · simpa only [localFirst, localSecond, Equiv.apply_symm_apply] using pairEq
  · exact precollision

/-- The literal first cluster factor of (5.10), on the actual subset
trajectories. This is not the complete three-factor paper multiplier. -/
def clusterSupportIndicator {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) : ℝ :=
  ∏ cluster : Definition57ExactCluster M.molecule,
    if actualMoleculeEvent hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial
      then 1 else 0

/-- Nonzero first-factor support supplies exactly the literal original
cluster events, including ungated Footnote 7. -/
theorem clusterSupportIndicator_ne_zero_iff {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (initial : Definition51FullConfiguration d N) :
    clusterSupportIndicator M boundary hd positive Lambda Gamma tau initial ≠ 0 ↔
      ∀ cluster : Definition57ExactCluster M.molecule,
        actualMoleculeEvent hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial := by
  unfold clusterSupportIndicator
  rw [definition55_finiteIndicatorProduct_eq_indicator_forall]
  split_ifs <;> simp_all

/-- One original-input AE set precedes nonzero cluster support, every
query and arbitrary history. Only the original event support supplies the
Footnote-7 clause; no such clause is asserted for arbitrary T inputs. -/
theorem ae_clusterSupport_collision_of_geometric_enabled
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1 initial ≠ 0 →
      ∀ (query : ℝ≥0) (history : AdmissibleHistory d M.molecule.data.incidence.lineCount epsilon query)
        (pair : DistinctParticlePair M.molecule.data.incidence.lineCount),
        query ≤ tau.1 →
        ParticlePairPrecollisionalAt epsilon
          (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) query pair →
        Definition317ActualGeometricDynamics.allOGeometricGoverning
          boundary.clusters.globalDeletion Identity.equivFin tau query history pair = true →
        ParticlePairCollisionAt epsilon
          (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) query pair := by
  filter_upwards [ae_physicalClusterProduct_collision_of_geometric_enabled
    M boundary hd positive Lambda Gamma tau] with initial collide
  intro supported
  have events := (clusterSupportIndicator_ne_zero_iff M boundary hd positive Lambda Gamma tau.1 initial).mp supported
  exact collide (fun cluster => Classical.choice (events cluster))

end
end Boltzmann.HardSphere.Section5ActualAE
