module

public import Boltzmann.Molecule.Definition73OneCollisionMaximalPieces
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# Virtual phases of the actual one-collision maximal pieces

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, printed
pages 27--28, and Definition 7.3, Remark 7.4 and Proposition 7.5,
printed pages 64--67, including the exact virtual phase in (7.15).

The virtual phase of each complete incoming piece is its literal input
phase; the outgoing piece has the actual ordered C serial-output phase.
The equalities follow from actual carrier membership at zero and time plus
one and injectivity of free transport, not a supplied phase alignment.

The event may be zero or the horizon. The outgoing carrier is global, so
time plus one remains a valid reader even beyond the horizon. No phase
family measurability, prescribed dynamics, or physical-indicator claim is
made. This is the piece-level coordinate bridge for Definitions 3.7--3.8
and the associated virtual phases in Definition 7.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Set
open scoped NNReal

noncomputable section

/-- The actual maximal piece has the literal incoming or C serial-output
virtual phase, in the original particle and branch order. -/
theorem definition73OneCollisionMaximalPiece_virtualPhase
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon)
    (horizon : ℝ≥0) (htime : time ≤ horizon) (particle : Fin 2) (side : Side) :
    (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
      horizon htime particle side).1.virtualPhase =
        match side with
        | .bottom => if particle = 0 then incoming.1 else incoming.2
        | .top => if particle = 0 then
            (definition73SerialOutput .C epsilon ((time : ℝ), incoming)).1 else
            (definition73SerialOutput .C epsilon ((time : ℝ), incoming)).2 := by
  cases side with
  | bottom =>
      have hzero : (0 : ℝ≥0) ∈
          (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
            horizon htime particle .bottom).1.times := by
        rw [definition73OneCollisionMaximalPiece_times]
        change (0 : ℝ≥0) ≤ time
        exact bot_le
      have hread := (definition73OneCollisionMaximalPiece hepsilon incoming time
        hstrict hradius horizon htime particle .bottom).1.eq_freeTransport_virtualPhase hzero
      rw [definition73OneCollisionMaximalPiece_particle] at hread
      simpa only [definition73OneCollisionTrajectory,
        ite_eq_left (show (0 : ℝ≥0) ≤ time from bot_le), NNReal.coe_zero,
        Kinetic.freeTransport_zero] using hread.symm
  | top =>
      have hafter : time < time + 1 := lt_add_of_pos_right time zero_lt_one
      have hpost : time + 1 ∈
          (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
            horizon htime particle .top).1.times := by
        rw [definition73OneCollisionMaximalPiece_times]
        change time < time + 1
        exact hafter
      have hread := (definition73OneCollisionMaximalPiece hepsilon incoming time
        hstrict hradius horizon htime particle .top).1.eq_freeTransport_virtualPhase hpost
      rw [definition73OneCollisionMaximalPiece_particle] at hread
      apply (Kinetic.freeTransportEquiv ((time + 1 : ℝ≥0) : ℝ)).injective
      simpa only [Kinetic.freeTransportEquiv_apply, definition73OneCollisionTrajectory,
        ite_eq_right (not_le_of_gt hafter)] using hread.symm

end

end Boltzmann.Molecule
