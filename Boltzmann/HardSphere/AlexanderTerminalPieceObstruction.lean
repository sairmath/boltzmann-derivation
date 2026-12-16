module

public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# A terminal-germ obstruction for local trajectory admissibility

A single particle is stationary at zero up to and including time one, then
stationary at a different position. This satisfies the existing localized
admissibility predicate on the closed interval, has no collisions, and has
two distinct global maximal free-flight pieces whose closures meet that
interval. Only one of those pieces contains zero.

This is a lower-level counterexample to recovering global terminal position
control, or initial-time membership of every relevant piece, from local
admissibility. It does not construct a complete topological-reduction
countermodel and does not refute the physical bridge for a globally
admissible modified-dynamics certificate. No source interface is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Filter Set
open scoped NNReal Topology

/-- A one-particle position jump just outside the closed observation window. -/
def alexanderTerminalPositionJump {d : ℕ} (q : Boltzmann.Position d) : RawTrajectory d 1 :=
  fun t _ => (if t ≤ 1 then 0 else q, 0)

private theorem terminalJump_discontinuities_empty {d : ℕ} (q : Boltzmann.Position d) :
    velocityDiscontinuityTimes (alexanderTerminalPositionJump q) = ∅ := by
  ext t
  constructor
  · rintro ⟨p, discontinuous⟩
    exact discontinuous (continuousAt_const :
      ContinuousAt (fun _ : ℝ≥0 => (0 : Boltzmann.Velocity d)) t)
  · exact False.elim

/-- The exact localized regularity clauses hold on the closed unit window. -/
theorem alexanderTerminalPositionJump_admissibleOn {d : ℕ}
    (q : Boltzmann.Position d) (ε : ℝ) :
    AdmissibleTrajectoryOn ε (alexanderTerminalPositionJump q) (Icc 0 1) where
  piecewiseAffine p := by
    refine ⟨∅, ?_, ?_⟩
    · simpa only [empty_inter] using (finite_empty : (∅ : Set ℝ≥0).Finite).isDiscrete
    · intro a b _ hb _ _
      refine ⟨0, 0, ?_, ?_⟩
      · intro t ht
        simp [trajectoryPosition, alexanderTerminalPositionJump, Boltzmann.position,
          ht.2.le.trans hb.2]
      · intro t _
        rfl
  positionContinuous p := by
    apply (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 => (0 : Boltzmann.Position d))
      (Icc 0 1)).congr
    intro t ht
    simp [trajectoryPosition, alexanderTerminalPositionJump, Boltzmann.position, ht.2]
  velocityLeftContinuous p t _ := continuousWithinAt_const
  discontinuityTimesDiscrete := by
    rw [terminalJump_discontinuities_empty, empty_inter]
    exact (finite_empty : (∅ : Set ℝ≥0).Finite).isDiscrete
  collisionLaw := by
    intro t _ discontinuous
    rw [terminalJump_discontinuities_empty] at discontinuous
    exact discontinuous.elim

/-- The jump carries no actual collision: its single particle has no partner. -/
theorem alexanderTerminalPositionJump_noCollision {d : ℕ}
    (q : Boltzmann.Position d) (ε : ℝ) (t : ℝ≥0) :
    ¬ CollisionAt ε (alexanderTerminalPositionJump q) t := by
  rintro ⟨i, j, _ω, collision⟩
  exact collision.precollisional.1 (Subsingleton.elim i j)

/-- The incoming stationary piece includes the terminal value. -/
def alexanderTerminalIncomingPiece {d : ℕ} (q : Boltzmann.Position d) :
    TrajectoryLinearPiece (alexanderTerminalPositionJump q) 1 where
  particle := 0
  times := Iic 1
  nonempty := ⟨0, by change (0 : ℝ≥0) ≤ 1; exact zero_le⟩
  ordConnected := inferInstance
  closureMeetsHorizon := ⟨0, subset_closure (show (0 : ℝ≥0) ∈ Iic 1 from by
    change (0 : ℝ≥0) ≤ 1; exact zero_le), le_rfl, zero_le⟩
  freeFlight := by
    refine ⟨0, 0, ?_, ?_⟩
    · intro t ht
      change t ≤ (1 : ℝ≥0) at ht
      simp [trajectoryPosition, alexanderTerminalPositionJump, Boltzmann.position, ht]
    · intro t _
      rfl

/-- The outgoing stationary piece is relevant solely through its terminal closure. -/
def alexanderTerminalOutgoingPiece {d : ℕ} (q : Boltzmann.Position d) :
    TrajectoryLinearPiece (alexanderTerminalPositionJump q) 1 where
  particle := 0
  times := Ioi 1
  nonempty := ⟨2, by change (1 : ℝ≥0) < 2; norm_num⟩
  ordConnected := inferInstance
  closureMeetsHorizon := ⟨1, by rw [closure_Ioi]; exact (le_rfl : (1 : ℝ≥0) ≤ 1),
    zero_le, le_rfl⟩
  freeFlight := by
    refine ⟨q, 0, ?_, ?_⟩
    · intro t ht
      change (1 : ℝ≥0) < t at ht
      simp [trajectoryPosition, alexanderTerminalPositionJump, Boltzmann.position,
        not_le_of_gt ht]
    · intro t _
      rfl

/-- The incoming halfline cannot be extended across the nonzero position jump. -/
theorem alexanderTerminalIncomingPiece_maximal {d : ℕ}
    (q : Boltzmann.Position d) (nonzero : q ≠ 0) :
    (alexanderTerminalIncomingPiece q).IsMaximal := by
  rw [TrajectoryLinearPiece.isMaximal_iff]
  intro larger contained t ht
  have zeroIn : 0 ∈ larger.times := contained.2 (by
    change (0 : ℝ≥0) ≤ 1; exact zero_le)
  obtain ⟨x, v, position, velocity⟩ := larger.freeFlight
  have zeroVelocity : v = 0 := (velocity zeroIn).symm
  have zeroPosition : x = 0 := by
    simpa [trajectoryPosition, alexanderTerminalPositionJump, Boltzmann.position] using
      (position zeroIn).symm
  have atT := position ht
  dsimp only at atT
  rw [zeroVelocity, zeroPosition, smul_zero, add_zero] at atT
  change t ≤ 1
  by_contra after
  have nonzeroAtT : q = 0 := by
    simpa [trajectoryPosition, alexanderTerminalPositionJump, Boltzmann.position, after] using atT
  exact nonzero nonzeroAtT

/-- The outgoing halfline cannot be extended back through the position jump. -/
theorem alexanderTerminalOutgoingPiece_maximal {d : ℕ}
    (q : Boltzmann.Position d) (nonzero : q ≠ 0) :
    (alexanderTerminalOutgoingPiece q).IsMaximal := by
  rw [TrajectoryLinearPiece.isMaximal_iff]
  intro larger contained t ht
  have twoIn : 2 ∈ larger.times := contained.2 (by change (1 : ℝ≥0) < 2; norm_num)
  obtain ⟨x, v, position, velocity⟩ := larger.freeFlight
  have zeroVelocity : v = 0 := (velocity twoIn).symm
  have outgoingPosition : x = q := by
    have atTwo := position twoIn
    dsimp only at atTwo
    rw [zeroVelocity, smul_zero, add_zero] at atTwo
    simpa [trajectoryPosition, alexanderTerminalPositionJump, Boltzmann.position] using atTwo.symm
  have atT := position ht
  dsimp only at atT
  rw [zeroVelocity, outgoingPosition, smul_zero, add_zero] at atT
  change 1 < t
  by_contra before
  have zeroAtT : 0 = q := by
    simpa [trajectoryPosition, alexanderTerminalPositionJump, Boltzmann.position,
      le_of_not_gt before] using atT
  exact nonzero zeroAtT.symm

/-- The local example is not globally admissible: its terminal position has
distinct actual value and right-hand limit. -/
theorem alexanderTerminalPositionJump_not_admissible {d : ℕ}
    (q : Boltzmann.Position d) (nonzero : q ≠ 0) (ε : ℝ) :
    ¬ AdmissibleTrajectory ε (alexanderTerminalPositionJump q) := by
  intro admissible
  have right : Tendsto (trajectoryPosition (alexanderTerminalPositionJump q) (0 : Fin 1))
      (𝓝[>] (1 : ℝ≥0)) (𝓝 q) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change (1 : ℝ≥0) < t at ht
    simp [trajectoryPosition, alexanderTerminalPositionJump, Boltzmann.position,
      not_le_of_gt ht]
  have atOne : Tendsto (trajectoryPosition (alexanderTerminalPositionJump q) (0 : Fin 1))
      (𝓝[>] (1 : ℝ≥0)) (𝓝 (0 : Boltzmann.Position d)) := by
    simpa [trajectoryPosition, alexanderTerminalPositionJump, Boltzmann.position] using
      ((admissible.positionContinuous (0 : Fin 1)).continuousAt.continuousWithinAt :
        ContinuousWithinAt (trajectoryPosition (alexanderTerminalPositionJump q) (0 : Fin 1))
          (Ioi (1 : ℝ≥0)) 1).tendsto
  have equal := tendsto_nhds_unique right atOne
  exact nonzero equal

/-- In every source dimension, local admissibility permits two distinct
same-particle maximal pieces meeting the horizon, one entirely after it.
This is not asserted to be a complete topological-reduction countermodel. -/
theorem exists_terminalPiece_localAdmissibility_obstruction {d : ℕ} (hd : 2 ≤ d) :
    ∃ γ : RawTrajectory d 1,
      AdmissibleTrajectoryOn 1 γ (Icc 0 1) ∧
      (∀ t, ¬ CollisionAt 1 γ t) ∧ ¬ AdmissibleTrajectory 1 γ ∧
      ∃ first second : MaximalTrajectoryLinearPiece γ 1,
        first.1.particle = second.1.particle ∧ first ≠ second ∧
        0 ∈ first.1.times ∧ 0 ∉ second.1.times ∧
        (1 : ℝ≥0) ∈ closure second.1.times := by
  let q : Boltzmann.Position d := PiLp.single 2 (⟨0, by omega⟩ : Fin d) (1 : ℝ)
  have nonzero : q ≠ 0 := by
    have unit : ‖q‖ = 1 := by simp [q]
    intro zero
    rw [zero, norm_zero] at unit
    norm_num at unit
  refine ⟨alexanderTerminalPositionJump q, alexanderTerminalPositionJump_admissibleOn q 1,
    alexanderTerminalPositionJump_noCollision q 1,
    alexanderTerminalPositionJump_not_admissible q nonzero 1,
    ⟨alexanderTerminalIncomingPiece q, alexanderTerminalIncomingPiece_maximal q nonzero⟩,
    ⟨alexanderTerminalOutgoingPiece q, alexanderTerminalOutgoingPiece_maximal q nonzero⟩,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro same
    have carriers := congrArg (fun piece : MaximalTrajectoryLinearPiece
      (alexanderTerminalPositionJump q) 1 => piece.1.times) same
    have member : (0 : ℝ≥0) ∈ (alexanderTerminalOutgoingPiece q).times :=
      carriers ▸ (show (0 : ℝ≥0) ∈ (alexanderTerminalIncomingPiece q).times from by
        change (0 : ℝ≥0) ≤ 1; exact zero_le)
    exact (by norm_num : ¬ (1 : ℝ≥0) < 0) member
  · change (0 : ℝ≥0) ≤ 1
    exact zero_le
  · change ¬ (1 : ℝ≥0) < 0
    exact not_lt_of_ge zero_le
  · change (1 : ℝ≥0) ∈ closure (Ioi 1)
    rw [closure_Ioi]
    exact (le_rfl : (1 : ℝ≥0) ≤ 1)

end Boltzmann.Molecule
