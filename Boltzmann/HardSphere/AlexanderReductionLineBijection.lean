module

public import Boltzmann.HardSphere.AlexanderCollisionLineContinuation
public import Boltzmann.HardSphere.AlexanderLineCarrierConnectedness
public import Boltzmann.HardSphere.AlexanderMaximalPieceClosure
public import Boltzmann.HardSphere.AlexanderReductionLineSurjectivity

/-!+# Actual particle lines are in bijection with physical particles

Global physical admissibility, already supplied by modified-dynamics
certificates, closes the terminal position germ. At a collision the incoming
piece includes the literal event value by left continuity; same-side
uniqueness and the certified serial traversal connect every incident piece
of that particle to the same line. At a regular particle phase, closure
contact identifies the pieces themselves. These physical facts discharge
the local gluing condition in the finite connected-cover argument.

The resulting bijection is the previously constructed physical ownership
map, not a new relabeling inferred from equal cardinalities. No nonoverlap,
terminal-collision-freedom, line-injectivity or gluing hypothesis is assumed.
The reduction's dimension, positive diameter, side incidence and exact
event/segment equivalences remain explicit through the certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.TopologicalReduction

open Boltzmann.HardSphere Set
open scoped NNReal

variable {d N : ℕ} {data : MoleculeData} {ε : ℝ}
  {γ : RawTrajectory d N} {τ : ℝ≥0}

private theorem line_eq_of_piece_eq (reduction : TopologicalReduction data ε γ τ)
    {first second : data.incidence.Edge}
    (equal : reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf first) =
      reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf second)) :
    data.incidence.lineOfEdge first = data.incidence.lineOfEdge second := by
  have segmentsEqual := reduction.segmentPieceEquiv.injective equal
  have member : second ∈ data.incidence.maximalOvSegmentEdges first := by
    change second ∈ (data.incidence.maximalOvSegmentOf first).1
    rw [segmentsEqual]
    exact data.incidence.mem_maximalOvSegmentOf second
  exact data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
    ((data.incidence.mem_maximalOvSegmentEdges first second).mp member)

/-- Every same-particle piece touching an actual collision belongs to the
line of its incoming edge, whether it contains the event, approaches from
below, or is an outgoing germ (including at the terminal horizon). -/
theorem lineOfEdge_eq_of_collision_closure
    (reduction : TopologicalReduction data ε γ τ) (admissible : AdmissibleTrajectory ε γ)
    (atom : data.incidence.CollisionAtom) {lower edge : data.incidence.Edge}
    (incoming : data.incidence.EdgeAtAtomOnSide atom.1 .bottom lower)
    (sameParticle : reduction.lineParticle (data.incidence.lineOfEdge edge) =
      reduction.lineParticle (data.incidence.lineOfEdge lower))
    (touches : (reduction.events.collisionEquiv atom).time ∈ closure
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.times) :
    data.incidence.lineOfEdge edge = data.incidence.lineOfEdge lower := by
  rw [reduction.lineParticle_lineOfEdge, reduction.lineParticle_lineOfEdge] at sameParticle
  have lowerTouches := reduction.edgePiece_touchesCollisionOnSide atom incoming
  have lowerMember := maximalTrajectoryLinearPiece_mem_of_approaches_bottom
    (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf lower)) lowerTouches.1
    (admissible.positionContinuous _).continuousAt (admissible.velocityLeftContinuous _ _)
  rcases TrajectoryLinearPiece.mem_or_approaches_of_mem_closure
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1 touches with
      member | before | after
  · exact line_eq_of_piece_eq reduction
      (maximalTrajectoryLinearPiece_eq_of_mem _ _ sameParticle member lowerMember)
  · exact line_eq_of_piece_eq reduction
      (maximalTrajectoryLinearPiece_eq_of_approaches_bottom _ _ sameParticle before lowerTouches.1)
  · obtain ⟨upper, serial, particle, upperTouches⟩ :=
      reduction.exists_top_collision_piece_on_same_line atom incoming
    have equal := maximalTrajectoryLinearPiece_eq_of_approaches_top _ _
      (sameParticle.trans particle) after upperTouches.1
    exact (line_eq_of_piece_eq reduction equal).trans serial.2.2.symm

/-- Physical global continuity, exact collision laws and genuine serial
incidence discharge closure gluing on the CLOSED reduction horizon. -/
theorem lineOfEdge_eq_of_sameParticle_closure
    (reduction : TopologicalReduction data ε γ τ) (admissible : AdmissibleTrajectory ε γ)
    (first second : data.incidence.Edge) (t : ℝ≥0)
    (within : t ∈ reductionTimeWindow data τ)
    (sameParticle : reduction.lineParticle (data.incidence.lineOfEdge first) =
      reduction.lineParticle (data.incidence.lineOfEdge second))
    (firstTouches : t ∈ closure
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf first)).1.times)
    (secondTouches : t ∈ closure
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf second)).1.times) :
    data.incidence.lineOfEdge first = data.incidence.lineOfEdge second := by
  let p := reduction.lineParticle (data.incidence.lineOfEdge first)
  by_cases regular : VelocityContinuousAt γ p t
  · apply line_eq_of_piece_eq reduction
    apply maximalTrajectoryLinearPiece_eq_of_closure_of_phaseContinuousAt _ _
      (by simpa only [reduction.lineParticle_lineOfEdge] using sameParticle)
      firstTouches secondTouches (admissible.positionContinuous _).continuousAt
    simpa only [p, reduction.lineParticle_lineOfEdge] using regular
  · have collision : CollisionAt ε γ t := admissible.collisionLaw ⟨p, regular⟩
    let event : CollisionOccurrenceOn ε γ (reductionHorizon data τ) :=
      ⟨t, within, collision⟩
    let atom := reduction.events.collisionEquiv.symm event
    have eventEqual : reduction.events.collisionEquiv atom = event :=
      reduction.events.collisionEquiv.apply_symm_apply event
    have timeEqual : (reduction.events.collisionEquiv atom).time = t :=
      congrArg CollisionOccurrenceOn.time eventEqual
    have participation : ParticleParticipatesInCollisionAt ε γ t p := by
      obtain ⟨i, j, normal, physical⟩ := collision
      rcases (physical.discontinuities.only p).mp regular with firstOwner | secondOwner
      · rw [firstOwner]
        exact ⟨j, normal, physical⟩
      · rw [secondOwner]
        exact ⟨i, -normal, physical.swap⟩
    obtain ⟨other, normal, physical⟩ := participation
    have atEvent : CollisionAtPair ε γ (reduction.events.collisionEquiv atom).time p other normal := by
      rw [timeEqual]
      exact physical
    let pair := data.incidence.bottomPortPair
      reduction.moleculeWellFormed.atomsHaveTwoBottomPorts atom.1
    have incoming : ∃ lower : data.incidence.Edge,
        data.incidence.EdgeAtAtomOnSide atom.1 .bottom lower ∧
        reduction.lineParticle (data.incidence.lineOfEdge lower) = p := by
      rcases reduction.bottomPortPair_lineParticle_eq_or_swap atom pair atEvent with
        ordered | reversed
      · exact ⟨_, ⟨pair.first, pair.first_mem, rfl⟩, ordered.1⟩
      · exact ⟨_, ⟨pair.second, pair.second_mem, rfl⟩, reversed.2⟩
    obtain ⟨lower, incident, owner⟩ := incoming
    have firstLine := reduction.lineOfEdge_eq_of_collision_closure admissible atom incident
      owner.symm (by simpa only [timeEqual] using firstTouches)
    have secondLine := reduction.lineOfEdge_eq_of_collision_closure admissible atom incident
      (sameParticle.symm.trans owner.symm) (by simpa only [timeEqual] using secondTouches)
    exact firstLine.trans secondLine.symm

/-- Actual physical line ownership is injective. Global admissibility is
consumed directly, not replaced by an assumed local gluing theorem. -/
theorem lineParticle_injective
    (reduction : TopologicalReduction data ε γ τ) (admissible : AdmissibleTrajectory ε γ) :
    Function.Injective reduction.lineParticle :=
  reduction.lineParticle_injective_of_closure_gluing
    (reduction.lineOfEdge_eq_of_sameParticle_closure admissible)

/-- The source lines and actual labeled particles are genuinely equivalent. -/
def lineParticleEquiv
    (reduction : TopologicalReduction data ε γ τ) (admissible : AdmissibleTrajectory ε γ) :
    data.incidence.Line ≃ Fin N :=
  Equiv.ofBijective reduction.lineParticle
    ⟨reduction.lineParticle_injective admissible, reduction.lineParticle_surjective⟩

/-- The bijection is exactly physical ownership, with no arbitrary relabeling. -/
theorem lineParticleEquiv_apply
    (reduction : TopologicalReduction data ε γ τ) (admissible : AdmissibleTrajectory ε γ)
    (line : data.incidence.Line) :
    reduction.lineParticleEquiv admissible line = reduction.lineParticle line := rfl

end Boltzmann.Molecule.TopologicalReduction
