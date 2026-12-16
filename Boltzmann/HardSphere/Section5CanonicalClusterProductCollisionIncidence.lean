module

public import Boltzmann.HardSphere.ExactPenroseCanonicalClusterSideIncidence
public import Boltzmann.HardSphere.Section5PhysicalClusterProductPieces
public import Boltzmann.HardSphere.Section5PhysicalClusterProductCollisions

/-!
# Original C-side incidences of the actual canonical cluster product

The canonical source construction has side-resolved C incidence through
its genuine deletion and component restriction. The existing actual
product collision correspondence keeps every original C clock. Complete
cluster paths and piece carriers then transfer both the original approach
and actual collision participation. No C-side law is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)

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
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (initial : Definition51FullConfiguration d N)
    (witnesses : (cluster : Definition57ExactCluster M.molecule) →
      Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial)
    (cluster : Definition57ExactCluster M.molecule)
    (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom)
    (segment : (boundary.clusters.molecule cluster).data.incidence.MaximalOvSegment) (side : Side)
    (incidence : segment.IncidentAtOnSide atom.1 side)
    (event : CollisionOccurrenceOn epsilon
      (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
      (associatedTransportTime M.molecule.data tau))
    (clock : event.time = (witnesses cluster).reduction.events.eventTime atom.1) :
    ((definition57PhysicalClusterProductSegmentPieceEquiv M boundary truncated initial witnesses)
      ((boundary.clusters.realizes cluster).deletedEdgeEquiv segment).1).1.TouchesCollisionOnSide side event := by
  let localPiece := (witnesses cluster).reduction.segmentPieceEquiv segment
  let localEvent := (witnesses cluster).reduction.events.collisionEquiv atom
  have touch := (witnesses cluster).reduction.collision_incidence atom segment side incidence
  have spec := definition57PhysicalClusterProductSegmentPieceEquiv_cluster
    M boundary truncated initial witnesses cluster segment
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
        (definition57PhysicalClusterProductTrajectory M boundary truncated initial) particle =
        trajectoryVelocity (definition53MoleculePartialTrajectory truncated
          (boundary.clusters.molecule cluster) initial) localPiece.1.particle := by
      funext time
      apply congrArg Boltzmann.velocity
      simpa only [Equiv.apply_symm_apply] using
        definition57PhysicalClusterProductTrajectory_cluster M boundary truncated initial time cluster
          (Identity.equivFin.symm localPiece.1.particle)
    obtain ⟨other, normal, localCollision⟩ := touch.2
    have discontinuous : VelocityDiscontinuousAt
        (definition57PhysicalClusterProductTrajectory M boundary truncated initial) particle event.time := by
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
theorem ae_definition57CanonicalClusterProduct_collisionEquiv_incidence
    (globalDeletion : AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ line : M.molecule.data.incidence.Line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
      M globalDeletion labelBounds labelInjective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial,
        ∃ correspondence : M.molecule.data.incidence.CollisionAtom ≃
            CollisionOccurrenceOn epsilon
              (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
              (associatedTransportTime M.molecule.data tau),
          (∀ (cluster : Definition57ExactCluster M.molecule)
            (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom),
            (correspondence ((boundary.clusters.realizes cluster).cAtomEquiv atom).1).time =
              (witnesses cluster).reduction.events.eventTime atom.1) ∧
          ∀ (atom : M.molecule.data.incidence.CollisionAtom)
            (segment : M.molecule.data.incidence.MaximalOvSegment) (side : Side),
            segment.IncidentAtOnSide atom.1 side →
              ((definition57PhysicalClusterProductSegmentPieceEquiv M boundary truncated initial witnesses)
                segment).1.TouchesCollisionOnSide side (correspondence atom) := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
    M globalDeletion labelBounds labelInjective
  filter_upwards [ae_definition57PhysicalClusterProduct_collisionEquiv M boundary truncated hd hepsilon]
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
  have touch := lift_collision_touch M boundary truncated initial witnesses cluster localAtom localSegment
    side localIncidence (correspondence atom) clock
  simpa only [segmentEq] using touch

end

end Boltzmann.HardSphere
