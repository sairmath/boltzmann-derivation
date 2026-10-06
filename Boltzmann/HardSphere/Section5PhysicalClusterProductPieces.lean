module

public import Boltzmann.HardSphere.Section5PhysicalClusterProductAdmissible
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Original maximal segments of the actual physical cluster product

The exact reconstructed cluster edge equivalences partition the ORIGINAL
maximal ov-segments. The actual cluster reductions realize these as maximal
linear pieces of the existing cluster partial trajectories. Each complete
particle path is unchanged when embedded in the actual global product,
so maximality and the full time carriers, including boundary germs, persist.
Every global piece is recovered from its actual particle's unique cluster.

This constructs the segmentPieceEquiv field for the original mixed
reduction. Neither an abstract correspondence nor a product reduction is
assumed. The original C/O event correspondence remains a separate step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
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

variable {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
  (initial : Definition51FullConfiguration d N)

private theorem product_read (time : ℝ≥0) (cluster : Definition57ExactCluster M.molecule)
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

private theorem freeFlight_iff (cluster : Definition57ExactCluster M.molecule)
    (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount)
    (times : Set ℝ≥0) :
    ParticleFreeFlightOn
        (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
        (particlePartition M boundary ⟨cluster, particle⟩) times ↔
      ParticleFreeFlightOn
        (definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial)
        particle times := by
  have positionEq : trajectoryPosition
      (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
      (particlePartition M boundary ⟨cluster, particle⟩) =
      trajectoryPosition
        (definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial)
        particle := funext fun time => congrArg Boltzmann.position
          (product_read M boundary truncated initial time cluster particle)
  have velocityEq : trajectoryVelocity
      (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
      (particlePartition M boundary ⟨cluster, particle⟩) =
      trajectoryVelocity
        (definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial)
        particle := funext fun time => congrArg Boltzmann.velocity
          (product_read M boundary truncated initial time cluster particle)
  unfold ParticleFreeFlightOn
  rw [positionEq, velocityEq]

private def liftPiece (cluster : Definition57ExactCluster M.molecule)
    (piece : TrajectoryLinearPiece
      (definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial) tau) :
    TrajectoryLinearPiece
      (definition57PhysicalClusterProductTrajectory M boundary truncated initial) tau where
  particle := particlePartition M boundary ⟨cluster, piece.particle⟩
  times := piece.times
  nonempty := piece.nonempty
  ordConnected := piece.ordConnected
  closureMeetsHorizon := piece.closureMeetsHorizon
  freeFlight := (freeFlight_iff M boundary truncated initial cluster piece.particle piece.times).mpr
    piece.freeFlight

private theorem liftPiece_maximal (cluster : Definition57ExactCluster M.molecule)
    (piece : TrajectoryLinearPiece
      (definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial) tau)
    (maximal : piece.IsMaximal) :
    (liftPiece M boundary truncated initial cluster piece).IsMaximal := by
  rw [TrajectoryLinearPiece.isMaximal_iff] at maximal ⊢
  intro larger contains
  let localLarger : TrajectoryLinearPiece
      (definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial) tau :=
    { particle := piece.particle
      times := larger.times
      nonempty := larger.nonempty
      ordConnected := larger.ordConnected
      closureMeetsHorizon := larger.closureMeetsHorizon
      freeFlight := (freeFlight_iff M boundary truncated initial cluster piece.particle larger.times).mp
        (by
          have particleEq : particlePartition M boundary ⟨cluster, piece.particle⟩ = larger.particle :=
            contains.1
          rw [particleEq]
          exact larger.freeFlight) }
  exact maximal localLarger ⟨rfl, contains.2⟩

private def liftMaximal :
    (Σ cluster : Definition57ExactCluster M.molecule,
      MaximalTrajectoryLinearPiece
        (definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial) tau) →
      MaximalTrajectoryLinearPiece
        (definition57PhysicalClusterProductTrajectory M boundary truncated initial) tau :=
  fun piece => ⟨liftPiece M boundary truncated initial piece.1 piece.2.1,
    liftPiece_maximal M boundary truncated initial piece.1 piece.2.1 piece.2.2⟩

private theorem liftMaximal_bijective :
    Function.Bijective (liftMaximal M boundary truncated initial) := by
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
        (definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial) tau :=
      { particle := particle
        times := piece.1.times
        nonempty := piece.1.nonempty
        ordConnected := piece.1.ordConnected
        closureMeetsHorizon := piece.1.closureMeetsHorizon
        freeFlight := (freeFlight_iff M boundary truncated initial cluster particle piece.1.times).mp
          (particleEq.symm ▸ piece.1.freeFlight) }
    have maximal : localPiece.IsMaximal := by
      rw [TrajectoryLinearPiece.isMaximal_iff]
      intro larger contains
      exact (TrajectoryLinearPiece.isMaximal_iff _).mp piece.2
        (liftPiece M boundary truncated initial cluster larger)
        ⟨particleEq.symm.trans (congrArg (fun p => particlePartition M boundary ⟨cluster, p⟩)
          contains.1), contains.2⟩
    refine ⟨⟨cluster, localPiece, maximal⟩, ?_⟩
    exact Subtype.ext (TrajectoryLinearPiece.ext particleEq rfl)

variable (witnesses : (cluster : Definition57ExactCluster M.molecule) →
  Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial)

private def clusterSegmentPieceEquiv (cluster : Definition57ExactCluster M.molecule) :
    (boundary.clusters.molecule cluster).data.incidence.MaximalOvSegment ≃
      MaximalTrajectoryLinearPiece
        (definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial) tau :=
  ((witnesses cluster).reduction.segmentPieceEquiv).trans
    (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece
      (definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial))
      ((boundary.clusters.molecule cluster).associatedTransportTime_eq tau)))

/-- The ORIGINAL mixed molecule's maximal ov-segments correspond to the
actual cluster product's maximal linear pieces, including full boundary
germs. Every map is built from its original cluster reconstruction and
actual reduction; no piece correspondence is assumed. -/
def definition57PhysicalClusterProductSegmentPieceEquiv :
    M.molecule.data.incidence.MaximalOvSegment ≃
      MaximalTrajectoryLinearPiece
        (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
        (associatedTransportTime M.molecule.data tau) :=
  (segmentPartition M boundary).symm.trans
    ((Equiv.sigmaCongrRight (clusterSegmentPieceEquiv M boundary truncated initial witnesses)).trans
      ((Equiv.ofBijective (liftMaximal M boundary truncated initial)
        (liftMaximal_bijective M boundary truncated initial)).trans
          (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece
            (definition57PhysicalClusterProductTrajectory M boundary truncated initial)) (by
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
theorem definition57PhysicalClusterProductSegmentPieceEquiv_cluster
    (cluster : Definition57ExactCluster M.molecule)
    (segment : (boundary.clusters.molecule cluster).data.incidence.MaximalOvSegment) :
    let original := ((boundary.clusters.realizes cluster).deletedEdgeEquiv segment).1
    let piece := definition57PhysicalClusterProductSegmentPieceEquiv M boundary truncated initial witnesses original
    let localPiece := (witnesses cluster).reduction.segmentPieceEquiv segment
    piece.1.times = localPiece.1.times ∧
      piece.1.particle = Identity.equivFin
        ((boundary.clusters.realizes cluster).lineEquiv
          (Identity.equivFin.symm localPiece.1.particle)).1 := by
  dsimp only
  have original : (segmentPartition M boundary) ⟨cluster, segment⟩ =
      ((boundary.clusters.realizes cluster).deletedEdgeEquiv segment).1 := rfl
  rw [← original]
  unfold definition57PhysicalClusterProductSegmentPieceEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
  have horizonEq : tau = associatedTransportTime M.molecule.data tau := by
    simp only [associatedTransportTime, associatedLayerCount,
      M.lowestLayer_eq, M.highestLayer_eq, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  rw [castPiece_times horizonEq, castPiece_particle horizonEq]
  change (liftPiece M boundary truncated initial cluster
      (clusterSegmentPieceEquiv M boundary truncated initial witnesses cluster segment).1).times = _ ∧
    (liftPiece M boundary truncated initial cluster
      (clusterSegmentPieceEquiv M boundary truncated initial witnesses cluster segment).1).particle = _
  dsimp only [liftPiece, clusterSegmentPieceEquiv, Equiv.trans_apply]
  rw [castPiece_times ((boundary.clusters.molecule cluster).associatedTransportTime_eq tau),
    castPiece_particle ((boundary.clusters.molecule cluster).associatedTransportTime_eq tau)]
  exact ⟨rfl, rfl⟩

/-- Every ORIGINAL raw edge is represented on its own canonical original
particle line. This includes empty lines and uses the actual reconstructed
edge/line incidence, not cardinality or a freely chosen labeling. -/
theorem definition57PhysicalClusterProductSegmentPieceEquiv_particle
    (edge : M.molecule.data.incidence.Edge) :
    (definition57PhysicalClusterProductSegmentPieceEquiv M boundary truncated initial witnesses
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
    (definition57PhysicalClusterProductSegmentPieceEquiv_cluster M boundary truncated initial witnesses
      cluster segment).2, localParticle, Equiv.symm_apply_apply]
  exact congrArg Identity.equivFin (sameLine.trans lineEq).symm

end

end Boltzmann.HardSphere
