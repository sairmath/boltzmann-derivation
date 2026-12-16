module

public import Boltzmann.Molecule.AssociatedReductionCollisionPair
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# Incidence completeness of an actual C-reduction

The original reduction supplies incidence in the forward direction. The
reverse follows from the actual binary collision law and uniqueness of a
maximal same-particle piece approaching from a prescribed side. This retains
edge identities and is independent of endpoint or layer normalization.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section
variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

private theorem piece_eq_of_side {side : Side}
    (first second : MaximalTrajectoryLinearPiece gamma (associatedTransportTime data tau))
    (particles : first.1.particle = second.1.particle) {time : ℝ≥0}
    (firstApproach : first.1.ApproachesTimeFromSide side time)
    (secondApproach : second.1.ApproachesTimeFromSide side time) : first = second := by
  cases side with
  | bottom =>
    exact maximalTrajectoryLinearPiece_eq_of_approaches_bottom
      first second particles firstApproach secondApproach
  | top =>
    exact maximalTrajectoryLinearPiece_eq_of_approaches_top
      first second particles firstApproach secondApproach

private theorem port_touch {atom : data.incidence.Atom}
    (kind : data.incidence.atomKind atom = .C) {port : data.incidence.Port}
    {side : Side} (owner : data.incidence.portAtom port = atom)
    (portSide : data.incidence.portSide port = side) :
    (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
      (data.incidence.portEdge port))).1.TouchesCollisionOnSide side
        (r.events.collisionEquiv ⟨atom, kind⟩) := by
  apply r.collision_incidence
  exact ⟨data.incidence.portEdge port, data.incidence.mem_maximalOvSegmentOf _,
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, owner, portSide, rfl⟩⟩

/-- Every represented maximal piece touching a genuine collision on a given
side has a molecular incidence there. No extra no-precollision hypothesis is
used: the actual binary collision and maximal-piece uniqueness suffice. -/
theorem segment_incidence_iff_touches
    (atom : data.incidence.CollisionAtom)
    (segment : data.incidence.MaximalOvSegment) (side : Side) :
    segment.IncidentAtOnSide atom.1 side ↔
      (r.segmentPieceEquiv segment).1.TouchesCollisionOnSide side
        (r.events.collisionEquiv atom) := by
  constructor
  · exact r.collision_incidence atom segment side
  · intro touch
    let p := r.moleculeWellFormed.definition73AtomBranchPresentationFamily atom.1
    obtain ⟨normal, collision⟩ := r.exists_collisionAtPair_incomingPieceParticles p atom.2
    rw [r.events.collision_time atom] at collision
    obtain ⟨other, normal', participation⟩ := touch.2
    have pair := participation.eq_or_swap collision
    have firstBottom := (data.incidence.mem_bottomPortsAt _ _).mp p.bottomFirst_mem
    have secondBottom := (data.incidence.mem_bottomPortsAt _ _).mp p.bottomSecond_mem
    have firstTop := (data.incidence.mem_topPortsAt _ _).mp p.topFirst_mem
    have secondTop := (data.incidence.mem_topPortsAt _ _).mp p.topSecond_mem
    have finish (port : data.incidence.Port)
        (owner : data.incidence.portAtom port = atom.1)
        (portSide : data.incidence.portSide port = side)
        (particles : (r.segmentPieceEquiv segment).1.particle =
          (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge port))).1.particle) :
        segment.IncidentAtOnSide atom.1 side := by
      have same := piece_eq_of_side (r.segmentPieceEquiv segment)
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
          (data.incidence.portEdge port))) particles touch.1
        (r.port_touch atom.2 owner portSide).1
      have segments := r.segmentPieceEquiv.injective same
      rw [segments]
      exact ⟨data.incidence.portEdge port, data.incidence.mem_maximalOvSegmentOf _,
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, owner, portSide, rfl⟩⟩
    cases side with
    | bottom =>
      rcases pair with pair | pair
      · exact finish p.bottomFirst firstBottom.1 firstBottom.2 pair.1
      · exact finish p.bottomSecond secondBottom.1 secondBottom.2 pair.1
    | top =>
      rcases pair with pair | pair
      · exact finish p.topFirst firstTop.1 firstTop.2
          (pair.1.trans (r.serialPieceParticles_eq p).1)
      · exact finish p.topSecond secondTop.1 secondTop.2
          (pair.1.trans (r.serialPieceParticles_eq p).2)

/-- On a C-only molecule the incidence is on the original edge itself,
since its maximal ov-segment contains exactly that edge. -/
theorem edge_incidence_iff_touches (onlyC : data.IsCMolecule)
    (atom : data.incidence.Atom) (edge : data.incidence.Edge) (side : Side) :
    data.incidence.EdgeAtAtomOnSide atom side edge ↔
      (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.TouchesCollisionOnSide
        side (r.events.collisionEquiv ⟨atom, onlyC atom⟩) := by
  rw [← r.segment_incidence_iff_touches]
  change _ ↔ ∃ edge' ∈ data.incidence.maximalOvSegmentEdges edge,
    data.incidence.EdgeAtAtomOnSide atom side edge'
  rw [onlyC.maximalOvSegmentEdges_eq_singleton]
  simp
end
end Boltzmann.Molecule.AssociatedTopologicalReduction
