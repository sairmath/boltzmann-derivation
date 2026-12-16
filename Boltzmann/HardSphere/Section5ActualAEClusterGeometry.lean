module

public import Boltzmann.HardSphere.Section5ActualAEClusterSupport
public import Boltzmann.HardSphere.Section5CanonicalClusterProductCollisionIncidence

/-!
# Actual subset-product maximal pieces and C-event incidence

The cluster witnesses here are exactly the original molecule events on the
actual AE subset dynamics. All particle lines, complete maximal-piece time
sets, original C-atoms and both incidence sides are retained. The physical
AE set precedes every reduction-witness choice. No reduction of the whole
product or equality of dynamics is an input.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule MeasureTheory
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

private def segmentPartition :
    (Σ cluster : Definition57ExactCluster M.molecule,
      (boundary.clusters.molecule cluster).data.incidence.MaximalOvSegment) ≃
        M.molecule.data.incidence.MaximalOvSegment :=
  (Equiv.sigmaCongrRight fun cluster => (boundary.clusters.realizes cluster).deletedEdgeEquiv).trans
    (Equiv.ofBijective (fun segment : Definition57ExactClusterEdge M => segment.2.1) (by
      constructor
      · rintro ⟨first, firstEdge⟩ ⟨second, secondEdge⟩ same
        change firstEdge.1 = secondEdge.1 at same
        have owners : first = second :=
          definition57ExactDeletedEdgeBelongsToCluster_unique M firstEdge.1 firstEdge.2
            (same.symm ▸ secondEdge.2)
        subst second
        exact congrArg (Sigma.mk first) (Subtype.ext same)
      · intro segment
        obtain ⟨cluster, member, _⟩ := definition57ExistsUnique_exactDeletedEdgeCluster M segment
        exact ⟨⟨cluster, segment, member⟩, rfl⟩))

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  {tau : ℝ≥0} (Lambda Gamma : ℕ)
  (initial : Definition51FullConfiguration d N)

private theorem product_read (time : ℝ≥0) (cluster : Definition57ExactCluster M.molecule)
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

private theorem freeFlight_iff (cluster : Definition57ExactCluster M.molecule)
    (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount)
    (times : Set ℝ≥0) :
    ParticleFreeFlightOn
        (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
        (particlePartition M boundary ⟨cluster, particle⟩) times ↔
      ParticleFreeFlightOn
        (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial)
        particle times := by
  have positionEq : trajectoryPosition
      (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
      (particlePartition M boundary ⟨cluster, particle⟩) =
      trajectoryPosition
        (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial)
        particle := funext fun time => congrArg Boltzmann.position
          (product_read M boundary hd positive Lambda Gamma initial time cluster particle)
  have velocityEq : trajectoryVelocity
      (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
      (particlePartition M boundary ⟨cluster, particle⟩) =
      trajectoryVelocity
        (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial)
        particle := funext fun time => congrArg Boltzmann.velocity
          (product_read M boundary hd positive Lambda Gamma initial time cluster particle)
  unfold ParticleFreeFlightOn
  rw [positionEq, velocityEq]

private def liftPiece (cluster : Definition57ExactCluster M.molecule)
    (piece : TrajectoryLinearPiece
      (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial) tau) :
    TrajectoryLinearPiece
      (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) tau where
  particle := particlePartition M boundary ⟨cluster, piece.particle⟩
  times := piece.times
  nonempty := piece.nonempty
  ordConnected := piece.ordConnected
  closureMeetsHorizon := piece.closureMeetsHorizon
  freeFlight := (freeFlight_iff M boundary hd positive Lambda Gamma initial cluster piece.particle piece.times).mpr
    piece.freeFlight

private theorem liftPiece_maximal (cluster : Definition57ExactCluster M.molecule)
    (piece : TrajectoryLinearPiece
      (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial) tau)
    (maximal : piece.IsMaximal) :
    (liftPiece M boundary hd positive Lambda Gamma initial cluster piece).IsMaximal := by
  rw [TrajectoryLinearPiece.isMaximal_iff] at maximal ⊢
  intro larger contains
  let localLarger : TrajectoryLinearPiece
      (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial) tau :=
    { particle := piece.particle
      times := larger.times
      nonempty := larger.nonempty
      ordConnected := larger.ordConnected
      closureMeetsHorizon := larger.closureMeetsHorizon
      freeFlight := (freeFlight_iff M boundary hd positive Lambda Gamma initial cluster piece.particle larger.times).mp
        (by
          have particleEq : particlePartition M boundary ⟨cluster, piece.particle⟩ = larger.particle :=
            contains.1
          rw [particleEq]
          exact larger.freeFlight) }
  exact maximal localLarger ⟨rfl, contains.2⟩

private def liftMaximal :
    (Σ cluster : Definition57ExactCluster M.molecule,
      MaximalTrajectoryLinearPiece
        (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial) tau) →
      MaximalTrajectoryLinearPiece
        (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) tau :=
  fun piece => ⟨liftPiece M boundary hd positive Lambda Gamma initial piece.1 piece.2.1,
    liftPiece_maximal M boundary hd positive Lambda Gamma initial piece.1 piece.2.1 piece.2.2⟩

private theorem liftMaximal_bijective :
    Function.Bijective (liftMaximal M boundary hd positive Lambda Gamma (tau := tau) initial) := by
  constructor
  · rintro ⟨first, firstPiece⟩ ⟨second, secondPiece⟩ same
    have particles := (particlePartition M boundary).injective
      (congrArg (fun piece => piece.1.particle) same)
    have owners := congrArg Sigma.fst particles
    dsimp only at owners
    subst second
    have particleEq : firstPiece.1.particle = secondPiece.1.particle :=
      eq_of_heq (Sigma.mk.inj particles).2
    have times := congrArg (fun piece => piece.1.times) same
    exact congrArg (Sigma.mk first) (Subtype.ext (TrajectoryLinearPiece.ext particleEq times))
  · intro piece
    obtain ⟨⟨cluster, particle⟩, particleEq⟩ := (particlePartition M boundary).surjective piece.1.particle
    let localPiece : TrajectoryLinearPiece
        (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial) tau :=
      { particle := particle
        times := piece.1.times
        nonempty := piece.1.nonempty
        ordConnected := piece.1.ordConnected
        closureMeetsHorizon := piece.1.closureMeetsHorizon
        freeFlight := (freeFlight_iff M boundary hd positive Lambda Gamma initial cluster particle piece.1.times).mp
          (particleEq.symm ▸ piece.1.freeFlight) }
    have maximal : localPiece.IsMaximal := by
      rw [TrajectoryLinearPiece.isMaximal_iff]
      intro larger contains
      exact (TrajectoryLinearPiece.isMaximal_iff _).mp piece.2
        (liftPiece M boundary hd positive Lambda Gamma initial cluster larger)
        ⟨particleEq.symm.trans (congrArg (fun p => particlePartition M boundary ⟨cluster, p⟩)
          contains.1), contains.2⟩
    refine ⟨⟨cluster, localPiece, maximal⟩, ?_⟩
    exact Subtype.ext (TrajectoryLinearPiece.ext particleEq rfl)

variable (witnesses : (cluster : Definition57ExactCluster M.molecule) →
  ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial)

private def clusterSegmentPieceEquiv (cluster : Definition57ExactCluster M.molecule) :
    (boundary.clusters.molecule cluster).data.incidence.MaximalOvSegment ≃
      MaximalTrajectoryLinearPiece
        (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial) tau :=
  ((witnesses cluster).reduction.segmentPieceEquiv).trans
    (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece
      (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial))
      ((boundary.clusters.molecule cluster).associatedTransportTime_eq tau)))

/-- The ORIGINAL mixed molecule's maximal ov-segments correspond to the
actual cluster product's maximal linear pieces, including full boundary
germs. Every map is built from its original cluster reconstruction and
actual reduction; no piece correspondence is assumed. -/
def physicalClusterProductSegmentPieceEquiv :
    M.molecule.data.incidence.MaximalOvSegment ≃
      MaximalTrajectoryLinearPiece
        (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
        (associatedTransportTime M.molecule.data tau) :=
  (segmentPartition M boundary).symm.trans
    ((Equiv.sigmaCongrRight (clusterSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses)).trans
      ((Equiv.ofBijective (liftMaximal M boundary hd positive Lambda Gamma initial)
        (liftMaximal_bijective M boundary hd positive Lambda Gamma initial)).trans
          (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece
            (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)) (by
              simp only [associatedTransportTime, associatedLayerCount,
                M.lowestLayer_eq, M.highestLayer_eq, Nat.sub_self, zero_add, Nat.cast_one, one_mul])))))

private theorem castPiece_particle {n : ℕ} {gamma : RawTrajectory d n}
    {first second : ℝ≥0} (same : first = second)
    (piece : MaximalTrajectoryLinearPiece gamma first) :
    (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece gamma) same) piece).1.particle =
      piece.1.particle := by
  subst second
  rfl

private theorem castPiece_times {n : ℕ} {gamma : RawTrajectory d n}
    {first second : ℝ≥0} (same : first = second)
    (piece : MaximalTrajectoryLinearPiece gamma first) :
    (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece gamma) same) piece).1.times =
      piece.1.times := by
  subst second
  rfl

/-- The original cluster segment is sent to its SAME actual piece-time
carrier and to its literal original particle-line embedding. -/
theorem physicalClusterProductSegmentPieceEquiv_cluster
    (cluster : Definition57ExactCluster M.molecule)
    (segment : (boundary.clusters.molecule cluster).data.incidence.MaximalOvSegment) :
    let original := ((boundary.clusters.realizes cluster).deletedEdgeEquiv segment).1
    let piece := physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses original
    let localPiece := (witnesses cluster).reduction.segmentPieceEquiv segment
    piece.1.times = localPiece.1.times ∧
      piece.1.particle = Identity.equivFin
        ((boundary.clusters.realizes cluster).lineEquiv
          (Identity.equivFin.symm localPiece.1.particle)).1 := by
  dsimp only
  have original : (segmentPartition M boundary) ⟨cluster, segment⟩ =
      ((boundary.clusters.realizes cluster).deletedEdgeEquiv segment).1 := rfl
  rw [← original]
  unfold physicalClusterProductSegmentPieceEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
  have horizonEq : tau = associatedTransportTime M.molecule.data tau := by
    simp only [associatedTransportTime, associatedLayerCount,
      M.lowestLayer_eq, M.highestLayer_eq, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  rw [castPiece_times horizonEq, castPiece_particle horizonEq]
  change (liftPiece M boundary hd positive Lambda Gamma initial cluster
      (clusterSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses cluster segment).1).times = _ ∧
    (liftPiece M boundary hd positive Lambda Gamma initial cluster
      (clusterSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses cluster segment).1).particle = _
  dsimp only [liftPiece, clusterSegmentPieceEquiv, Equiv.trans_apply]
  rw [castPiece_times ((boundary.clusters.molecule cluster).associatedTransportTime_eq tau),
    castPiece_particle ((boundary.clusters.molecule cluster).associatedTransportTime_eq tau)]
  exact ⟨rfl, rfl⟩

/-- Every ORIGINAL raw edge is represented on its own canonical original
particle line. This includes empty lines and uses the actual reconstructed
edge/line incidence, not cardinality or a freely chosen labeling. -/
theorem physicalClusterProductSegmentPieceEquiv_particle
    (edge : M.molecule.data.incidence.Edge) :
    (physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses
      (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.particle =
        Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge) := by
  obtain ⟨⟨cluster, segment⟩, originalEq⟩ := (segmentPartition M boundary).surjective
    (M.molecule.data.incidence.maximalOvSegmentOf edge)
  change ((boundary.clusters.realizes cluster).deletedEdgeEquiv segment).1 =
    M.molecule.data.incidence.maximalOvSegmentOf edge at originalEq
  obtain ⟨localEdge, localMember⟩ := segment.nonempty
  have localSegmentEq : (boundary.clusters.molecule cluster).data.incidence.maximalOvSegmentOf
      localEdge = segment :=
    ((boundary.clusters.molecule cluster).data.incidence.existsUnique_maximalOvSegment localEdge).unique
      ((boundary.clusters.molecule cluster).data.incidence.mem_maximalOvSegmentOf localEdge) localMember
  have localParticle : ((witnesses cluster).reduction.segmentPieceEquiv segment).1.particle =
      Identity.equivFin ((boundary.clusters.molecule cluster).data.incidence.lineOfEdge localEdge) := by
    rw [← localSegmentEq]
    exact (witnesses cluster).particleLines localEdge
  have onLocal : Definition57DeletedEdgeOnLine (boundary.clusters.molecule cluster).data segment
      ((boundary.clusters.molecule cluster).data.incidence.lineOfEdge localEdge) :=
    ⟨localEdge, localMember, rfl⟩
  obtain ⟨representative, member, lineEq⟩ :=
    ((boundary.clusters.realizes cluster).deletedEdgeOnLine_iff segment
      ((boundary.clusters.molecule cluster).data.incidence.lineOfEdge localEdge)).mp onLocal
  rw [originalEq] at member
  have sameLine := M.molecule.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
    ((M.molecule.data.incidence.mem_maximalOvSegmentEdges edge representative).mp member)
  rw [← originalEq,
    (physicalClusterProductSegmentPieceEquiv_cluster M boundary hd positive Lambda Gamma initial witnesses
      cluster segment).2, localParticle, Equiv.symm_apply_apply]
  exact congrArg Identity.equivFin (sameLine.trans lineEq).symm

end
noncomputable section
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
variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

private theorem cAtom_owner_unique (atom : M.molecule.data.incidence.CAtom)
    (first second : Definition57ExactCluster M.molecule)
    (inFirst : atom ∈ definition57ExactClusterCAtoms M.molecule first)
    (inSecond : atom ∈ definition57ExactClusterCAtoms M.molecule second) : first = second := by
  obtain ⟨firstEdge, firstSide, firstOwner, firstIncidence⟩ :=
    (definition57_mem_exactClusterCAtoms_iff M.molecule first atom).mp inFirst
  obtain ⟨secondEdge, secondSide, secondOwner, secondIncidence⟩ :=
    (definition57_mem_exactClusterCAtoms_iff M.molecule second atom).mp inSecond
  have joined : M.molecule.data.incidence.SameDeletedCluster firstEdge secondEdge :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨atom.1, firstSide, secondSide,
      atom.2, firstIncidence, secondIncidence⟩)
  exact firstOwner.symm.trans
    (((M.molecule.data.incidence.deletedClusterOfEdge_eq_iff _ _).mpr joined).trans secondOwner)

private def cAtomPartition :
    (Σ cluster : Definition57ExactCluster M.molecule,
      (boundary.clusters.molecule cluster).data.incidence.CollisionAtom) ≃
        M.molecule.data.incidence.CollisionAtom :=
  (Equiv.sigmaCongrRight fun cluster => (boundary.clusters.realizes cluster).cAtomEquiv).trans
    (Equiv.ofBijective
      (fun atom : Σ cluster : Definition57ExactCluster M.molecule,
        Definition57ExactClusterCAtom M.molecule cluster => atom.2.1) (by
      constructor
      · rintro ⟨first, firstAtom⟩ ⟨second, secondAtom⟩ same
        change firstAtom.1 = secondAtom.1 at same
        have owners := cAtom_owner_unique M firstAtom.1 first second firstAtom.2
          (same.symm ▸ secondAtom.2)
        subst second
        exact congrArg (Sigma.mk first) (Subtype.ext same)
      · intro atom
        let pair := M.molecule.data.incidence.bottomPortPair
          M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1
        let edge := M.molecule.data.incidence.portEdge pair.first
        let cluster := definition57ExactClusterOfEdge M.molecule edge
        have member : atom ∈ definition57ExactClusterCAtoms M.molecule cluster :=
          (definition57_mem_exactClusterCAtoms_iff M.molecule cluster atom).mpr
            ⟨edge, .bottom, rfl, M.molecule.data.incidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
        exact ⟨⟨cluster, atom, member⟩, rfl⟩))

/-- The original C-atoms biject onto the actual product's collisions,
with the exact old event time on every original reconstructed cluster.
Both witness choice and correspondence construction follow ONE physical AE. -/
theorem ae_physicalClusterProduct_collisionEquiv
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial,
        ∃ correspondence : M.molecule.data.incidence.CollisionAtom ≃
            CollisionOccurrenceOn epsilon
              (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
              (associatedTransportTime M.molecule.data tau),
          ∀ (cluster : Definition57ExactCluster M.molecule)
            (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom),
            (correspondence ((boundary.clusters.realizes cluster).cAtomEquiv atom).1).time =
              (witnesses cluster).reduction.events.eventTime atom.1 := by
  filter_upwards [ae_cluster_atom_times_ne hd positive M boundary,
    ae_physicalClusterProduct_admissible M boundary hd positive Lambda Gamma tau]
    with initial separated admissible
  intro witnesses
  let product := physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial
  let clusterTrajectory := fun cluster =>
    moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial
  let partition := particlePartition M boundary
  have velocityRead (cluster : Definition57ExactCluster M.molecule)
      (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
      trajectoryVelocity product (partition ⟨cluster, particle⟩) =
        trajectoryVelocity (clusterTrajectory cluster) particle := by
    funext time
    apply congrArg Boltzmann.velocity
    change physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial time
        (Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv
          (Identity.equivFin.symm particle)).1) = _
    simpa only [Equiv.apply_symm_apply] using
      physicalClusterProductTrajectory_cluster M boundary hd positive Lambda Gamma initial time
        cluster (Identity.equivFin.symm particle)
  have discontinuous_iff (cluster : Definition57ExactCluster M.molecule)
      (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) (time : ℝ≥0) :
      VelocityDiscontinuousAt product (partition ⟨cluster, particle⟩) time ↔
        VelocityDiscontinuousAt (clusterTrajectory cluster) particle time := by
    simp only [VelocityDiscontinuousAt, VelocityContinuousAt, velocityRead]
  have originalHorizon : associatedTransportTime M.molecule.data tau = tau := by
    simp only [associatedTransportTime, associatedLayerCount, M.lowestLayer_eq,
      M.highestLayer_eq, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  have localAdmissible (cluster : Definition57ExactCluster M.molecule) :
      AdmissibleTrajectoryOn epsilon (clusterTrajectory cluster) (Set.Icc 0 tau) := by
    simpa only [associatedReductionTimeWindow,
      (boundary.clusters.molecule cluster).associatedTransportTime_eq] using
      (witnesses cluster).reduction.trajectoryAdmissible
  let collisionMap :
      (Σ cluster : Definition57ExactCluster M.molecule,
        (boundary.clusters.molecule cluster).data.incidence.CollisionAtom) →
      CollisionOccurrenceOn epsilon product (associatedTransportTime M.molecule.data tau) := by
    rintro ⟨cluster, atom⟩
    let localEvent := (witnesses cluster).reduction.events.collisionEquiv atom
    have inWindow : localEvent.time ∈ Set.Icc 0 (associatedTransportTime M.molecule.data tau) := by
      rw [originalHorizon]
      simpa only [(boundary.clusters.molecule cluster).associatedTransportTime_eq] using
        localEvent.time_mem_window
    refine ⟨localEvent.time, inWindow, ?_⟩
    obtain ⟨particle, discontinuous⟩ := collisionTimes_subset_velocityDiscontinuityTimes
      localEvent.collisionAt
    exact (admissible witnesses).collisionLaw inWindow
      ⟨partition ⟨cluster, particle⟩, (discontinuous_iff cluster particle localEvent.time).mpr discontinuous⟩
  have timeRead (cluster : Definition57ExactCluster M.molecule)
      (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom) :
      (collisionMap ⟨cluster, atom⟩).time =
        (witnesses cluster).reduction.events.eventTime atom.1 :=
    ((witnesses cluster).reduction.events.collision_time atom).symm
  have bijective : Function.Bijective collisionMap := by
    constructor
    · rintro ⟨first, firstAtom⟩ ⟨second, secondAtom⟩ same
      have times : (witnesses first).reduction.events.eventTime firstAtom.1 =
          (witnesses second).reduction.events.eventTime secondAtom.1 :=
        (timeRead first firstAtom).symm.trans
          ((congrArg CollisionOccurrenceOn.time same).trans (timeRead second secondAtom))
      by_cases sameOwner : first = second
      · subst second
        have atoms : firstAtom = secondAtom := by
          apply (witnesses first).reduction.events.collisionEquiv.injective
          apply Subtype.ext
          exact ((witnesses first).reduction.events.collision_time firstAtom).symm.trans
            (times.trans ((witnesses first).reduction.events.collision_time secondAtom))
        exact congrArg (Sigma.mk first) atoms
      · exact False.elim (separated first second sameOwner
          (witnesses first) (witnesses second) firstAtom.1 secondAtom.1 times)
    · intro event
      obtain ⟨particle, discontinuous⟩ := collisionTimes_subset_velocityDiscontinuityTimes event.collisionAt
      obtain ⟨⟨cluster, localParticle⟩, particleEq⟩ := partition.surjective particle
      rw [← particleEq] at discontinuous
      have localDiscontinuous := (discontinuous_iff cluster localParticle event.time).mp discontinuous
      have inWindow : event.time ∈ Set.Icc 0 tau := by
        simpa only [originalHorizon] using event.time_mem_window
      have inAssociated : event.time ∈ Set.Icc 0
          (associatedTransportTime (boundary.clusters.molecule cluster).data tau) := by
        simpa only [(boundary.clusters.molecule cluster).associatedTransportTime_eq] using inWindow
      let localEvent : CollisionOccurrenceOn epsilon (clusterTrajectory cluster)
          (associatedTransportTime (boundary.clusters.molecule cluster).data tau) :=
        ⟨event.time, inAssociated,
          (localAdmissible cluster).collisionLaw inWindow ⟨localParticle, localDiscontinuous⟩⟩
      obtain ⟨atom, atomEq⟩ := (witnesses cluster).reduction.events.collisionEquiv.surjective localEvent
      refine ⟨⟨cluster, atom⟩, ?_⟩
      apply Subtype.ext
      have clockEq := congrArg CollisionOccurrenceOn.time atomEq
      exact clockEq
  let correspondence := (cAtomPartition M boundary).symm.trans (Equiv.ofBijective collisionMap bijective)
  refine ⟨correspondence, ?_⟩
  intro cluster atom
  have original : (cAtomPartition M boundary) ⟨cluster, atom⟩ =
      ((boundary.clusters.realizes cluster).cAtomEquiv atom).1 := rfl
  change (collisionMap ((cAtomPartition M boundary).symm _)).time = _
  rw [← original, Equiv.symm_apply_apply]
  exact timeRead cluster atom
private theorem exists_cluster_atom
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (atom : M.molecule.data.incidence.CollisionAtom) :
    ∃ (cluster : Definition57ExactCluster M.molecule)
      (localAtom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom),
      ((boundary.clusters.realizes cluster).cAtomEquiv localAtom).1 = atom := by
  let pair := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1
  let edge := M.molecule.data.incidence.portEdge pair.first
  let cluster := definition57ExactClusterOfEdge M.molecule edge
  have member : atom ∈ definition57ExactClusterCAtoms M.molecule cluster :=
    (definition57_mem_exactClusterCAtoms_iff M.molecule cluster atom).mpr
      ⟨edge, .bottom, rfl, M.molecule.data.incidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
  obtain ⟨localAtom, equal⟩ := (boundary.clusters.realizes cluster).cAtomEquiv.surjective ⟨atom, member⟩
  exact ⟨cluster, localAtom, congrArg Subtype.val equal⟩

private theorem lift_collision_touch
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) {tau : ℝ≥0}
    (initial : Definition51FullConfiguration d N)
    (witnesses : (cluster : Definition57ExactCluster M.molecule) →
      ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial)
    (cluster : Definition57ExactCluster M.molecule)
    (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom)
    (segment : (boundary.clusters.molecule cluster).data.incidence.MaximalOvSegment) (side : Side)
    (incidence : segment.IncidentAtOnSide atom.1 side)
    (event : CollisionOccurrenceOn epsilon
      (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
      (associatedTransportTime M.molecule.data tau))
    (clock : event.time = (witnesses cluster).reduction.events.eventTime atom.1) :
    ((physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses)
      ((boundary.clusters.realizes cluster).deletedEdgeEquiv segment).1).1.TouchesCollisionOnSide side event := by
  let localPiece := (witnesses cluster).reduction.segmentPieceEquiv segment
  let localEvent := (witnesses cluster).reduction.events.collisionEquiv atom
  have touch := (witnesses cluster).reduction.collision_incidence atom segment side incidence
  have spec := physicalClusterProductSegmentPieceEquiv_cluster
    M boundary hd positive Lambda Gamma initial witnesses cluster segment
  dsimp only at spec
  have clockEq : event.time = localEvent.time :=
    clock.trans ((witnesses cluster).reduction.events.collision_time atom)
  constructor
  · cases side <;>
      simpa only [TrajectoryLinearPiece.ApproachesTimeFromSide, spec.1, clockEq] using touch.1
  · rw [spec.2]
    let particle := Identity.equivFin
      ((boundary.clusters.realizes cluster).lineEquiv (Identity.equivFin.symm localPiece.1.particle)).1
    have velocityRead : trajectoryVelocity
        (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) particle =
        trajectoryVelocity (moleculePartialTrajectory hd positive Lambda Gamma
          (boundary.clusters.molecule cluster) initial) localPiece.1.particle := by
      funext time
      apply congrArg Boltzmann.velocity
      simpa only [Equiv.apply_symm_apply] using
        physicalClusterProductTrajectory_cluster M boundary hd positive Lambda Gamma initial time cluster
          (Identity.equivFin.symm localPiece.1.particle)
    obtain ⟨other, normal, localCollision⟩ := touch.2
    have discontinuous : VelocityDiscontinuousAt
        (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) particle event.time := by
      simpa only [VelocityDiscontinuousAt, VelocityContinuousAt, velocityRead, clockEq] using
        localCollision.discontinuities.first
    obtain ⟨first, second, normal, collision⟩ := event.collisionAt
    rcases (collision.discontinuities.only particle).mp discontinuous with same | same
    · change ParticleParticipatesInCollisionAt epsilon _ event.time particle
      rw [same]
      exact ⟨second, normal, collision⟩
    · change ParticleParticipatesInCollisionAt epsilon _ event.time particle
      rw [same]
      exact ⟨first, -normal, collision.swap⟩

/-- The actual canonical product's C-event correspondence preserves EVERY
original C-side incidence as well as each actual reconstructed C clock.
All witnesses are chosen after the original physical-input AE quantifier. -/
theorem ae_canonicalClusterProduct_collisionEquiv_incidence
    (globalDeletion : AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ line : M.molecule.data.incidence.Line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ)
    (tau : ℝ≥0) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
      M globalDeletion labelBounds labelInjective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial,
        ∃ correspondence : M.molecule.data.incidence.CollisionAtom ≃
            CollisionOccurrenceOn epsilon
              (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial)
              (associatedTransportTime M.molecule.data tau),
          (∀ (cluster : Definition57ExactCluster M.molecule)
            (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom),
            (correspondence ((boundary.clusters.realizes cluster).cAtomEquiv atom).1).time =
              (witnesses cluster).reduction.events.eventTime atom.1) ∧
          ∀ (atom : M.molecule.data.incidence.CollisionAtom)
            (segment : M.molecule.data.incidence.MaximalOvSegment) (side : Side),
            segment.IncidentAtOnSide atom.1 side →
              ((physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses)
                segment).1.TouchesCollisionOnSide side (correspondence atom) := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
    M globalDeletion labelBounds labelInjective
  filter_upwards [ae_physicalClusterProduct_collisionEquiv M boundary hd positive Lambda Gamma tau]
    with initial good
  intro witnesses
  obtain ⟨correspondence, read⟩ := good witnesses
  refine ⟨correspondence, read, ?_⟩
  intro atom segment side incidence
  obtain ⟨cluster, localAtom, atomEq⟩ := exists_cluster_atom M boundary atom
  obtain ⟨edge, edgeMember, edgeIncidence⟩ := incidence
  have atomMember : atom ∈ definition57ExactClusterCAtoms M.molecule cluster :=
    atomEq ▸ ((boundary.clusters.realizes cluster).cAtomEquiv localAtom).2
  have owner := definition57ExactClusterOfEdge_eq_of_edgeAtAtomOnSide
    M.molecule cluster atom atomMember edgeIncidence
  let ownedSegment : Definition57ExactClusterDeletedEdge M cluster :=
    ⟨segment, edge, edgeMember, owner⟩
  let localSegment := (boundary.clusters.realizes cluster).deletedEdgeEquiv.symm ownedSegment
  have segmentEq : ((boundary.clusters.realizes cluster).deletedEdgeEquiv localSegment).1 = segment :=
    congrArg Subtype.val ((boundary.clusters.realizes cluster).deletedEdgeEquiv.apply_symm_apply ownedSegment)
  have sideLaw : localSegment.IncidentAtOnSide localAtom.1 side ↔
      ((boundary.clusters.realizes cluster).deletedEdgeEquiv localSegment).1.IncidentAtOnSide
        ((boundary.clusters.realizes cluster).cAtomEquiv localAtom).1.1 side :=
    definition57ExactCanonicalCluster_cAtom_incidentAtOnSide_iff
      M globalDeletion cluster localAtom localSegment side
  have localIncidence : localSegment.IncidentAtOnSide localAtom.1 side := by
    apply sideLaw.mpr
    rw [segmentEq, atomEq]
    exact ⟨edge, edgeMember, edgeIncidence⟩
  have clock : (correspondence atom).time =
      (witnesses cluster).reduction.events.eventTime localAtom.1 := by
    rw [← atomEq]
    exact read cluster localAtom
  have touch := lift_collision_touch M boundary hd positive Lambda Gamma initial witnesses cluster localAtom localSegment
    side localIncidence (correspondence atom) clock
  simpa only [segmentEq] using touch

end
end Boltzmann.HardSphere.Section5ActualAE
