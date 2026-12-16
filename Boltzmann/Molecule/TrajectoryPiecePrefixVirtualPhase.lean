module

public import Boltzmann.Molecule.TrajectoryPieceUniqueness
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# Actual piece phases agree at a common side germ inside a closed history

Two possibly different global continuations of the same closed history
have the same virtual phase on same-particle pieces approaching the same
strictly interior event from the same side. The carriers themselves need
not agree outside the history. Order-connectedness and the actual side
germs produce a common carrier time inside the closed history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TrajectoryLinearPiece
open Classical Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Same-side actual germs strictly before the shared closed-history
endpoint determine the SAME virtual phase, even when the two trajectories
or piece horizons differ. Bottom germs at zero retain their explicit
initial-membership convention. No global continuation agreement is used. -/
theorem virtualPhase_eq_of_same_side_closed_history
    {d N : ℕ} {gamma delta : RawTrajectory d N} {firstHorizon secondHorizon cutoff time : ℝ≥0}
    (first : TrajectoryLinearPiece gamma firstHorizon)
    (second : TrajectoryLinearPiece delta secondHorizon)
    (history : ∀ query ≤ cutoff, gamma query = delta query)
    (particle : first.particle = second.particle)
    (inside : time < cutoff) (side : Side)
    (firstGerm : first.ApproachesTimeFromSide side time)
    (secondGerm : second.ApproachesTimeFromSide side time) :
    first.virtualPhase = second.virtualPhase := by
  have shared (query : ℝ≥0) (bounded : query ≤ cutoff)
      (firstMember : query ∈ first.times) (secondMember : query ∈ second.times) :
      first.virtualPhase = second.virtualPhase := by
    apply (Kinetic.freeTransportEquiv (query : ℝ)).injective
    change Kinetic.freeTransport (query : ℝ) first.virtualPhase =
      Kinetic.freeTransport (query : ℝ) second.virtualPhase
    exact (first.eq_freeTransport_virtualPhase firstMember).symm.trans
      ((congrArg (fun state => state first.particle) (history query bounded)).trans
        ((congrArg (delta query) particle).trans (second.eq_freeTransport_virtualPhase secondMember)))
  cases side with
  | bottom =>
    rcases firstGerm with firstClosure | ⟨rfl, firstZero⟩
    · rcases secondGerm with secondClosure | ⟨rfl, secondZero⟩
      · have nonempty : (first.times ∩ Iio time).Nonempty := by
          by_contra denied
          have empty := Set.not_nonempty_iff_eq_empty.mp denied
          rw [empty, closure_empty] at firstClosure
          exact Set.notMem_empty _ firstClosure
        obtain ⟨lower, firstLower, lowerBefore⟩ := nonempty
        obtain ⟨middle, aboveLower, secondMiddle, middleBefore⟩ :=
          mem_closure_iff.mp secondClosure (Ioi lower) isOpen_Ioi lowerBefore
        obtain ⟨upper, aboveMiddle, firstUpper, _⟩ :=
          mem_closure_iff.mp firstClosure (Ioi middle) isOpen_Ioi middleBefore
        have firstMiddle := first.ordConnected.out firstLower firstUpper
          ⟨aboveLower.le, aboveMiddle.le⟩
        exact shared middle (middleBefore.trans inside).le firstMiddle secondMiddle
      · have empty : first.times ∩ Iio (0 : ℝ≥0) = ∅ := by ext query; simp
        rw [empty, closure_empty] at firstClosure
        exact False.elim (Set.notMem_empty _ firstClosure)
    · rcases secondGerm with secondClosure | ⟨_, secondZero⟩
      · have empty : second.times ∩ Iio (0 : ℝ≥0) = ∅ := by ext query; simp
        rw [empty, closure_empty] at secondClosure
        exact False.elim (Set.notMem_empty _ secondClosure)
      · exact shared 0 inside.le firstZero secondZero
  | top =>
    obtain ⟨upper, firstUpper, timeBeforeUpper⟩ :=
      TrajectoryLinearPiece.exists_lt_of_approaches_top firstGerm
    obtain ⟨middle, belowBound, secondMiddle, timeBeforeMiddle⟩ :=
      mem_closure_iff.mp secondGerm (Iio (min upper cutoff)) isOpen_Iio
        (lt_min timeBeforeUpper inside)
    obtain ⟨lower, belowMiddle, firstLower, _⟩ :=
      mem_closure_iff.mp firstGerm (Iio middle) isOpen_Iio timeBeforeMiddle
    have firstMiddle := first.ordConnected.out firstLower firstUpper
      ⟨belowMiddle.le, (belowBound.trans_le (min_le_left _ _)).le⟩
    exact shared middle (belowBound.trans_le (min_le_right _ _)).le firstMiddle secondMiddle

end
end Boltzmann.Molecule.TrajectoryLinearPiece
