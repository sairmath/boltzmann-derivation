module

public import Boltzmann.HardSphere.AlexanderReductionCollisionEndpoints

/-!
# Continuing physical collision pieces along their actual line

The certified molecular traversal continues every bottom incidence through
the same atom to a top incidence on the same line, and conversely. The
reduction therefore assigns the same physical particle to these serial
pieces, preserving their incoming and outgoing approaches.

Conversely, a physical maximal piece approaching a collision from either
side and participating in that collision is the genuine image of an incident
segment. The bottom-port physical pair theorem selects its particle; serial
continuation supplies the outgoing case; maximal-piece uniqueness identifies
the actual carrier. No global line-particle injectivity premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- The certified line traversal continues every bottom-side edge through
the same atom to its genuine serial top-side partner. -/
theorem RawIncidence.LinePathWellFormed.alexander_exists_serialAt_of_bottom_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} {edge : M.Edge}
    (incident : M.EdgeAtAtomOnSide atom .bottom edge) :
    ∃ upper : M.Edge, M.SerialAt atom edge upper := by
  obtain ⟨port, member, owner⟩ := incident
  obtain ⟨upper, serial⟩ := hpath.exists_serialAt_portEdge member
  refine ⟨upper, ?_⟩
  simpa only [owner] using serial

namespace TopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {ε : ℝ}
  {γ : RawTrajectory d N} {τ : ℝ≥0}

/-- Serial pieces have the same actual physical particle because their
literal molecular line owner is preserved. -/
theorem serial_pieceParticle_eq
    (reduction : TopologicalReduction data ε γ τ)
    {atom : data.incidence.Atom} {lower upper : data.incidence.Edge}
    (serial : data.incidence.SerialAt atom lower upper) :
    (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf lower)).1.particle =
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf upper)).1.particle :=
  reduction.edgePieceParticle_eq_of_sameLine serial.2.2

/-- A represented incoming collision edge has an outgoing serial edge on
the same line, with the same physical particle and the actual outgoing germ. -/
theorem exists_top_collision_piece_on_same_line
    (reduction : TopologicalReduction data ε γ τ)
    (atom : data.incidence.CollisionAtom) {lower : data.incidence.Edge}
    (incident : data.incidence.EdgeAtAtomOnSide atom.1 .bottom lower) :
    ∃ upper : data.incidence.Edge,
      data.incidence.SerialAt atom.1 lower upper ∧
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf lower)).1.particle =
        (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf upper)).1.particle ∧
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf upper)).1.TouchesCollisionOnSide
        .top (reduction.events.collisionEquiv atom) := by
  obtain ⟨upper, serial⟩ :=
    reduction.moleculeWellFormed.linePathWellFormed.alexander_exists_serialAt_of_bottom_incidence
      incident
  exact ⟨upper, serial, reduction.serial_pieceParticle_eq serial,
    reduction.edgePiece_touchesCollisionOnSide atom serial.2.1⟩

/-- The same continuation is recoverable in reverse from an outgoing
edge, with an actual incoming serial partner and unchanged particle owner. -/
theorem exists_bottom_collision_piece_on_same_line
    (reduction : TopologicalReduction data ε γ τ)
    (atom : data.incidence.CollisionAtom) {upper : data.incidence.Edge}
    (incident : data.incidence.EdgeAtAtomOnSide atom.1 .top upper) :
    ∃ lower : data.incidence.Edge,
      data.incidence.SerialAt atom.1 lower upper ∧
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf lower)).1.particle =
        (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf upper)).1.particle ∧
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf lower)).1.TouchesCollisionOnSide
        .bottom (reduction.events.collisionEquiv atom) := by
  obtain ⟨lower, serial⟩ :=
    reduction.moleculeWellFormed.linePathWellFormed.exists_serialAt_of_top_incidence incident
  exact ⟨lower, serial, reduction.serial_pieceParticle_eq serial,
    reduction.edgePiece_touchesCollisionOnSide atom serial.1⟩

/-- Physical collision-side incidence is reflected through the genuine
segment/piece equivalence, including the incoming-value convention at zero. -/
theorem maximalPiece_collision_side_incident
    (reduction : TopologicalReduction data ε γ τ)
    (atom : data.incidence.CollisionAtom)
    (piece : MaximalTrajectoryLinearPiece γ (reductionHorizon data τ)) {side : Side}
    (touches : piece.1.TouchesCollisionOnSide side (reduction.events.collisionEquiv atom)) :
    (reduction.segmentPieceEquiv.symm piece).IncidentAtOnSide atom.1 side := by
  have identify : ∀ edge : data.incidence.Edge,
      data.incidence.EdgeAtAtomOnSide atom.1 side edge →
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle =
        piece.1.particle →
      (reduction.segmentPieceEquiv.symm piece).IncidentAtOnSide atom.1 side := by
    intro edge incident owner
    have represented := reduction.edgePiece_touchesCollisionOnSide atom incident
    have equal : reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge) = piece := by
      cases side with
      | bottom =>
          exact maximalTrajectoryLinearPiece_eq_of_approaches_bottom _ _ owner
            represented.1 touches.1
      | top =>
          exact maximalTrajectoryLinearPiece_eq_of_approaches_top _ _ owner
            represented.1 touches.1
    rw [← equal, Equiv.symm_apply_apply]
    exact ⟨edge, data.incidence.mem_maximalOvSegmentOf edge, incident⟩
  have incoming : ∃ lower : data.incidence.Edge,
      data.incidence.EdgeAtAtomOnSide atom.1 .bottom lower ∧
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf lower)).1.particle =
        piece.1.particle := by
    obtain ⟨other, normal, collision⟩ := touches.2
    let pair := data.incidence.bottomPortPair
      reduction.moleculeWellFormed.atomsHaveTwoBottomPorts atom.1
    rcases reduction.bottomPortPair_lineParticle_eq_or_swap atom pair collision with
      ordered | reversed
    · refine ⟨data.incidence.portEdge pair.first, ⟨pair.first, pair.first_mem, rfl⟩, ?_⟩
      exact (reduction.lineParticle_lineOfEdge _).symm.trans ordered.1
    · refine ⟨data.incidence.portEdge pair.second, ⟨pair.second, pair.second_mem, rfl⟩, ?_⟩
      exact (reduction.lineParticle_lineOfEdge _).symm.trans reversed.2
  obtain ⟨lower, incident, owner⟩ := incoming
  cases side with
  | bottom => exact identify lower incident owner
  | top =>
      obtain ⟨upper, serial, sameParticle, _outgoing⟩ :=
        reduction.exists_top_collision_piece_on_same_line atom incident
      exact identify upper serial.2.1 (sameParticle.symm.trans owner)

end TopologicalReduction

end Boltzmann.Molecule
