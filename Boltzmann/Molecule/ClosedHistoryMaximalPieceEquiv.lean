module

public import Boltzmann.Molecule.TrajectoryPieceClosedHistoryCarrier
public import Boltzmann.Molecule.TrajectoryMaximalPieceThroughTime

/-!
# Complete maximal-piece correspondence inside a shared closed history

For two raw trajectories with the same closed history, every global maximal
piece actually meeting that history has a unique matching global maximal
piece of the other trajectory. The correspondence preserves the physical
particle, the complete carrier inside the history and the virtual phase.
It is built from actual maximal-piece existence and shared-time uniqueness.

The carriers consist of pieces with an ACTUAL member in the closed history.
A piece meeting the boundary only in closure is not silently included.
The global pieces themselves are kept, and no equality of their carriers
outside the history or molecular atom/edge identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private abbrev ObservedPiece {d N : ℕ} (gamma : RawTrajectory d N) (horizon cutoff : ℝ≥0) :=
  {piece : MaximalTrajectoryLinearPiece gamma horizon // (piece.1.times ∩ Icc 0 cutoff).Nonempty}

private theorem observedPiece_eq_of_readers
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon cutoff : ℝ≥0}
    (first second : ObservedPiece gamma horizon cutoff)
    (particle : first.1.1.particle = second.1.1.particle)
    (carrier : first.1.1.times ∩ Icc 0 cutoff = second.1.1.times ∩ Icc 0 cutoff) : first = second := by
  obtain ⟨time, member⟩ := first.2
  have secondMember : time ∈ second.1.1.times := (carrier ▸ member).1
  exact Subtype.ext (maximalTrajectoryLinearPiece_eq_of_mem first.1 second.1 particle member.1 secondMember)

private theorem exists_matchingPiece
    {d N : ℕ} {gamma delta : RawTrajectory d N} {firstHorizon secondHorizon cutoff : ℝ≥0}
    (history : ∀ time ≤ cutoff, gamma time = delta time)
    (secondBound : cutoff ≤ secondHorizon) (first : ObservedPiece gamma firstHorizon cutoff) :
    ∃ second : ObservedPiece delta secondHorizon cutoff,
      second.1.1.particle = first.1.1.particle ∧
        second.1.1.times ∩ Icc 0 cutoff = first.1.1.times ∩ Icc 0 cutoff := by
  obtain ⟨time, member⟩ := first.2
  obtain ⟨second, properties, _⟩ := existsUnique_maximalTrajectoryLinearPiece_through_time
    delta secondHorizon first.1.1.particle time (member.2.2.trans secondBound)
  refine ⟨⟨second, time, properties.2, member.2⟩, properties.1, ?_⟩
  exact maximalTrajectoryLinearPiece_closedHistory_carrier_eq second first.1
    (fun time before => (history time before).symm) properties.1 member.2.2 properties.2 member.1

private def matchingPiece
    {d N : ℕ} {gamma delta : RawTrajectory d N} {firstHorizon secondHorizon cutoff : ℝ≥0}
    (history : ∀ time ≤ cutoff, gamma time = delta time)
    (secondBound : cutoff ≤ secondHorizon) (first : ObservedPiece gamma firstHorizon cutoff) :
    ObservedPiece delta secondHorizon cutoff :=
  Classical.choose (exists_matchingPiece history secondBound first)

private theorem matchingPiece_spec
    {d N : ℕ} {gamma delta : RawTrajectory d N} {firstHorizon secondHorizon cutoff : ℝ≥0}
    (history : ∀ time ≤ cutoff, gamma time = delta time)
    (secondBound : cutoff ≤ secondHorizon) (first : ObservedPiece gamma firstHorizon cutoff) :
    (matchingPiece history secondBound first).1.1.particle = first.1.1.particle ∧
      (matchingPiece history secondBound first).1.1.times ∩ Icc 0 cutoff = first.1.1.times ∩ Icc 0 cutoff :=
  Classical.choose_spec (exists_matchingPiece history secondBound first)

/-- The actual global maximal pieces meeting a common closed history are
in bijection. Boundary-only closure pieces are not added to these explicit
carriers, and no global continuation equality is required. -/
def closedHistoryMaximalPieceEquiv
    {d N : ℕ} {gamma delta : RawTrajectory d N} {firstHorizon secondHorizon cutoff : ℝ≥0}
    (history : ∀ time ≤ cutoff, gamma time = delta time)
    (firstBound : cutoff ≤ firstHorizon) (secondBound : cutoff ≤ secondHorizon) :
    {piece : MaximalTrajectoryLinearPiece gamma firstHorizon // (piece.1.times ∩ Icc 0 cutoff).Nonempty} ≃
      {piece : MaximalTrajectoryLinearPiece delta secondHorizon // (piece.1.times ∩ Icc 0 cutoff).Nonempty} where
  toFun := matchingPiece history secondBound
  invFun := matchingPiece (fun time before => (history time before).symm) firstBound
  left_inv first := by
    have forward := matchingPiece_spec history secondBound first
    have backward := matchingPiece_spec (fun time before => (history time before).symm)
      firstBound (matchingPiece history secondBound first)
    exact observedPiece_eq_of_readers _ _ (backward.1.trans forward.1) (backward.2.trans forward.2)
  right_inv second := by
    have backward := matchingPiece_spec (fun time before => (history time before).symm) firstBound second
    have forward := matchingPiece_spec history secondBound
      (matchingPiece (fun time before => (history time before).symm) firstBound second)
    exact observedPiece_eq_of_readers _ _ (forward.1.trans backward.1) (forward.2.trans backward.2)

/-- The complete correspondence reads the SAME physical particle, exact
closed-history carrier and virtual phase. Its global carriers can differ
after the history endpoint, including after an incoming terminal value. -/
theorem closedHistoryMaximalPieceEquiv_readers
    {d N : ℕ} {gamma delta : RawTrajectory d N} {firstHorizon secondHorizon cutoff : ℝ≥0}
    (history : ∀ time ≤ cutoff, gamma time = delta time)
    (firstBound : cutoff ≤ firstHorizon) (secondBound : cutoff ≤ secondHorizon)
    (piece : {piece : MaximalTrajectoryLinearPiece gamma firstHorizon // (piece.1.times ∩ Icc 0 cutoff).Nonempty}) :
    ((closedHistoryMaximalPieceEquiv history firstBound secondBound) piece).1.1.particle = piece.1.1.particle ∧
      ((closedHistoryMaximalPieceEquiv history firstBound secondBound) piece).1.1.times ∩ Icc 0 cutoff =
        piece.1.1.times ∩ Icc 0 cutoff ∧
      ((closedHistoryMaximalPieceEquiv history firstBound secondBound) piece).1.1.virtualPhase =
        piece.1.1.virtualPhase := by
  have readers := matchingPiece_spec history secondBound piece
  refine ⟨readers.1, readers.2, ?_⟩
  obtain ⟨time, member⟩ := piece.2
  have matchedMember : time ∈ (matchingPiece history secondBound piece).1.1.times :=
    (readers.2.symm ▸ member).1
  apply (Kinetic.freeTransportEquiv (time : ℝ)).injective
  change Kinetic.freeTransport (time : ℝ) (matchingPiece history secondBound piece).1.1.virtualPhase =
    Kinetic.freeTransport (time : ℝ) piece.1.1.virtualPhase
  calc
    _ = delta time (matchingPiece history secondBound piece).1.1.particle :=
      ((matchingPiece history secondBound piece).1.1.eq_freeTransport_virtualPhase matchedMember).symm
    _ = delta time piece.1.1.particle := congrArg (delta time) readers.1
    _ = gamma time piece.1.1.particle := congrArg (fun state => state piece.1.1.particle) (history time member.2.2).symm
    _ = _ := piece.1.1.eq_freeTransport_virtualPhase member.1

end
end Boltzmann.Molecule
