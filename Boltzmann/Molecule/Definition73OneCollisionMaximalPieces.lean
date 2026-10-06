module

public import Boltzmann.Molecule.Definition73OneCollisionTrajectory
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Exact maximal pieces of the constructed one-collision trajectory

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and Proposition 7.5,
printed pages 27--28 and 66--67. For the actual incoming/serial-output
trajectory, every particle has exactly its incoming `Iic time` piece and
outgoing `Ioi time` piece. These are genuine global maximal free-flight
carriers, not intervals truncated to the selected horizon.

The existing strict contact data prove the velocity mismatch through the
actual collision's velocity discontinuities. Constant velocity on any
larger free-flight carrier then prevents extension across the event.
Every other maximal piece shares a time with one of these two pieces;
the existing maximal-piece uniqueness theorem proves exact exhaustion.

The resulting equivalence preserves actual particle and temporal side.
Time zero retains the incoming singleton, and an event at the horizon
retains the outgoing carrier through its closure. No maximal-existence,
cardinality, admissibility, phase-alignment or jump hypothesis is supplied.
This does not yet construct a molecule or a prescribed-dynamics certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem oneCollision_velocity_ne {d : ℕ} {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon) (particle : Fin 2) :
    (if particle = 0 then incoming.1 else incoming.2).2 ≠
      (if particle = 0 then
        (definition73SerialOutput .C epsilon ((time : ℝ), incoming)).1 else
        (definition73SerialOutput .C epsilon ((time : ℝ), incoming)).2).2 := by
  have hcollision := collisionAtPair_definition73OneCollisionTrajectory
    hepsilon incoming time hstrict hradius
  have hjump : VelocityDiscontinuousAt
      (definition73OneCollisionTrajectory epsilon incoming time) particle time := by
    fin_cases particle
    · exact hcollision.discontinuities.first
    · exact hcollision.discontinuities.second
  intro heq
  apply hjump
  change ContinuousAt (trajectoryVelocity
    (definition73OneCollisionTrajectory epsilon incoming time) particle) time
  have hconstant : trajectoryVelocity
      (definition73OneCollisionTrajectory epsilon incoming time) particle =
      fun _ : ℝ≥0 ↦ (if particle = 0 then incoming.1 else incoming.2).2 := by
    funext s
    by_cases hs : s ≤ time <;>
      simp [trajectoryVelocity, definition73OneCollisionTrajectory,
        Boltzmann.velocity, Kinetic.freeTransport, hs, heq]
  rw [hconstant]
  exact continuousAt_const

private def oneCollisionLinearPiece {d : ℕ} (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) (time horizon : ℝ≥0)
    (htime : time ≤ horizon) (particle : Fin 2) (side : Side) :
    TrajectoryLinearPiece (definition73OneCollisionTrajectory epsilon incoming time)
      horizon := by
  cases side with
  | bottom =>
      refine
        { particle := particle
          times := Iic time
          nonempty := ⟨time, by change time ≤ time; exact le_rfl⟩
          ordConnected := ordConnected_Iic
          closureMeetsHorizon := ⟨time, subset_closure
            (show time ∈ Iic time by change time ≤ time; exact le_rfl), bot_le, htime⟩
          freeFlight := ?_ }
      refine ⟨(if particle = 0 then incoming.1 else incoming.2).1,
        (if particle = 0 then incoming.1 else incoming.2).2, ?_, ?_⟩ <;>
        intro s hs <;> change s ≤ time at hs <;>
        simp [trajectoryPosition, trajectoryVelocity, definition73OneCollisionTrajectory,
          Boltzmann.position, Boltzmann.velocity, Kinetic.freeTransport, hs]
  | top =>
      let outgoing := definition73SerialOutput .C epsilon ((time : ℝ), incoming)
      refine
        { particle := particle
          times := Ioi time
          nonempty := ⟨time + 1, lt_add_of_pos_right time zero_lt_one⟩
          ordConnected := ordConnected_Ioi
          closureMeetsHorizon := ⟨time, ?_, bot_le, htime⟩
          freeFlight := ?_ }
      · rw [closure_Ioi]
        change time ≤ time
        exact le_rfl
      · refine ⟨(if particle = 0 then outgoing.1 else outgoing.2).1,
          (if particle = 0 then outgoing.1 else outgoing.2).2, ?_, ?_⟩ <;>
          intro s hs <;> change time < s at hs <;>
          simp [trajectoryPosition, trajectoryVelocity, definition73OneCollisionTrajectory,
            Boltzmann.position, Boltzmann.velocity, Kinetic.freeTransport,
            not_le_of_gt hs, outgoing]

private theorem oneCollisionLinearPiece_isMaximal {d : ℕ} {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon)
    (horizon : ℝ≥0) (htime : time ≤ horizon) (particle : Fin 2) (side : Side) :
    (oneCollisionLinearPiece epsilon incoming time horizon htime particle side).IsMaximal := by
  have hmismatch := oneCollision_velocity_ne hepsilon incoming time hstrict hradius particle
  rw [TrajectoryLinearPiece.isMaximal_iff]
  intro larger hcontains s hs
  obtain ⟨_position, velocity, _hposition, hvelocity⟩ := larger.freeFlight
  cases side with
  | bottom =>
      have hparticle : particle = larger.particle := hcontains.1
      change s ≤ time
      by_contra hnot
      have hafter : time < s := lt_of_not_ge hnot
      have hevent : time ∈ larger.times := hcontains.2
        (show time ∈ Iic time by change time ≤ time; exact le_rfl)
      have heq : trajectoryVelocity
          (definition73OneCollisionTrajectory epsilon incoming time) particle time =
          trajectoryVelocity
            (definition73OneCollisionTrajectory epsilon incoming time) particle s := by
        rw [hparticle]
        exact (hvelocity hevent).trans (hvelocity hs).symm
      apply hmismatch
      simpa [trajectoryVelocity, definition73OneCollisionTrajectory,
        Boltzmann.velocity, Kinetic.freeTransport, not_le_of_gt hafter] using heq
  | top =>
      have hparticle : particle = larger.particle := hcontains.1
      change time < s
      by_contra hnot
      have hbefore : s ≤ time := le_of_not_gt hnot
      have hafter : time < time + 1 := lt_add_of_pos_right time zero_lt_one
      have hpost : time + 1 ∈ larger.times := hcontains.2 hafter
      have heq : trajectoryVelocity
          (definition73OneCollisionTrajectory epsilon incoming time) particle s =
          trajectoryVelocity
            (definition73OneCollisionTrajectory epsilon incoming time) particle (time + 1) := by
        rw [hparticle]
        exact (hvelocity hs).trans (hvelocity hpost).symm
      apply hmismatch
      simpa [trajectoryVelocity, definition73OneCollisionTrajectory,
        Boltzmann.velocity, Kinetic.freeTransport, hbefore, not_le_of_gt hafter] using heq

variable {d : ℕ} {epsilon : ℝ}
  (hepsilon : 0 < epsilon) (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
  (hstrict : (time : ℝ) ∈ definition73IncomingTimes
    (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
  (hradius : ‖incoming.1.1 - incoming.2.1 +
    (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon)
  (horizon : ℝ≥0) (htime : time ≤ horizon)

/-- The actual globally maximal incoming or outgoing free-flight piece
of one particle, retaining its entire original time carrier. -/
def definition73OneCollisionMaximalPiece (particle : Fin 2) (side : Side) :
    MaximalTrajectoryLinearPiece
      (definition73OneCollisionTrajectory epsilon incoming time) horizon :=
  ⟨oneCollisionLinearPiece epsilon incoming time horizon htime particle side,
    oneCollisionLinearPiece_isMaximal hepsilon incoming time hstrict hradius
      horizon htime particle side⟩

/-- The constructed maximal piece retains the literal particle label. -/
theorem definition73OneCollisionMaximalPiece_particle (particle : Fin 2) (side : Side) :
    (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
      horizon htime particle side).1.particle = particle := by
  cases side <;> rfl

/-- The exact global carriers, not horizon-truncated intervals. -/
theorem definition73OneCollisionMaximalPiece_times (particle : Fin 2) (side : Side) :
    (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
      horizon htime particle side).1.times =
      match side with | .bottom => Iic time | .top => Ioi time := by
  cases side <;> rfl

/-- Any actual maximal piece is exactly one of the two constructed pieces
of its original particle. This is carrier equality, not a counting result. -/
theorem definition73OneCollisionMaximalPiece_exhaustive
    (piece : MaximalTrajectoryLinearPiece
      (definition73OneCollisionTrajectory epsilon incoming time) horizon) :
    piece = definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
        horizon htime piece.1.particle .bottom ∨
      piece = definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
        horizon htime piece.1.particle .top := by
  obtain ⟨s, hs⟩ := piece.1.nonempty
  by_cases hside : s ≤ time
  · left
    exact maximalTrajectoryLinearPiece_eq_of_mem piece
      (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
        horizon htime piece.1.particle .bottom) rfl hs hside
  · right
    exact maximalTrajectoryLinearPiece_eq_of_mem piece
      (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
        horizon htime piece.1.particle .top) rfl hs (lt_of_not_ge hside)

/-- An explicit equivalence with the actual complete maximal-piece carrier.
The first coordinate is the particle and the second is its temporal side. -/
def definition73OneCollisionMaximalPieceEquiv :
    (Fin 2 × Side) ≃ MaximalTrajectoryLinearPiece
      (definition73OneCollisionTrajectory epsilon incoming time) horizon :=
  Equiv.ofBijective
    (fun pair ↦ definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
      horizon htime pair.1 pair.2) (by
    constructor
    · rintro ⟨first, firstSide⟩ ⟨second, secondSide⟩ heq
      have hparticle := congrArg (fun piece ↦ piece.1.particle) heq
      simp only [definition73OneCollisionMaximalPiece_particle] at hparticle
      apply Prod.ext hparticle
      cases firstSide <;> cases secondSide
      · rfl
      · have htimes := congrArg (fun piece ↦ piece.1.times) heq
        change Iic time = Ioi time at htimes
        have hfalse : time ∈ Ioi time := htimes ▸
          (show time ∈ Iic time by change time ≤ time; exact le_rfl)
        exact False.elim ((lt_irrefl time) hfalse)
      · have htimes := congrArg (fun piece ↦ piece.1.times) heq
        change Ioi time = Iic time at htimes
        have hfalse : time ∈ Ioi time := htimes.symm ▸
          (show time ∈ Iic time by change time ≤ time; exact le_rfl)
        exact False.elim ((lt_irrefl time) hfalse)
      · rfl
    · intro piece
      rcases definition73OneCollisionMaximalPiece_exhaustive hepsilon incoming time
        hstrict hradius horizon htime piece with hbottom | htop
      · exact ⟨(piece.1.particle, .bottom), hbottom.symm⟩
      · exact ⟨(piece.1.particle, .top), htop.symm⟩)

end

end Boltzmann.Molecule
