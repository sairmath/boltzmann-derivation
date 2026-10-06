module

public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Exact maximal-piece carriers inside a shared closed history

Two genuine global maximal pieces on the same particle and sharing one
history time have identical carriers throughout that closed history. Each
piece's restricted carrier can be united with the other global piece:
the shared value aligns the affine laws, and maximality absorbs the union.
Neither global carrier is truncated or asserted equal outside the history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem closed_history_slice_subset
    {d N : ℕ} {gamma delta : RawTrajectory d N} {firstHorizon secondHorizon cutoff shared : ℝ≥0}
    (first : TrajectoryLinearPiece gamma firstHorizon)
    (second : MaximalTrajectoryLinearPiece delta secondHorizon)
    (history : ∀ time ≤ cutoff, gamma time = delta time)
    (particle : first.particle = second.1.particle)
    (sharedBound : shared ≤ cutoff) (firstMember : shared ∈ first.times) (secondMember : shared ∈ second.1.times) :
    first.times ∩ Icc 0 cutoff ⊆ second.1.times := by
  let slice := first.times ∩ Icc 0 cutoff
  have inSlice : shared ∈ slice := ⟨firstMember, zero_le, sharedBound⟩
  have flight : ParticleFreeFlightOn delta second.1.particle slice := by
    obtain ⟨position, velocity, positions, velocities⟩ := first.freeFlight
    refine ⟨position, velocity, ?_, ?_⟩
    · intro time member
      change (delta time second.1.particle).1 = _
      rw [← history time member.2.2, ← particle]
      exact positions member.1
    · intro time member
      change (delta time second.1.particle).2 = _
      rw [← history time member.2.2, ← particle]
      exact velocities member.1
  have connected : slice.OrdConnected := first.ordConnected.inter inferInstance
  let larger : TrajectoryLinearPiece delta secondHorizon :=
    { particle := second.1.particle
      times := second.1.times ∪ slice
      nonempty := second.1.nonempty.mono Set.subset_union_left
      ordConnected := ordConnected_union_of_mem second.1.ordConnected connected secondMember inSlice
      closureMeetsHorizon := second.1.closureMeetsHorizon.mono
        (Set.inter_subset_inter_left _ (closure_mono Set.subset_union_left))
      freeFlight := particleFreeFlightOn_union second.1.freeFlight flight secondMember inSlice }
  exact Set.subset_union_right.trans
    ((second.1.isMaximal_iff.mp second.2) larger ⟨rfl, Set.subset_union_left⟩)

/-- Genuine maximal pieces on a common physical line and sharing one time
have the SAME entire carrier inside their shared closed history, even if
their global continuations and horizons differ. Both endpoints are kept. -/
theorem maximalTrajectoryLinearPiece_closedHistory_carrier_eq
    {d N : ℕ} {gamma delta : RawTrajectory d N} {firstHorizon secondHorizon cutoff shared : ℝ≥0}
    (first : MaximalTrajectoryLinearPiece gamma firstHorizon)
    (second : MaximalTrajectoryLinearPiece delta secondHorizon)
    (history : ∀ time ≤ cutoff, gamma time = delta time)
    (particle : first.1.particle = second.1.particle)
    (sharedBound : shared ≤ cutoff) (firstMember : shared ∈ first.1.times) (secondMember : shared ∈ second.1.times) :
    first.1.times ∩ Icc 0 cutoff = second.1.times ∩ Icc 0 cutoff := by
  apply Set.Subset.antisymm
  · intro time member
    exact ⟨closed_history_slice_subset first.1 second history particle sharedBound firstMember secondMember member,
      member.2⟩
  · intro time member
    exact ⟨closed_history_slice_subset second.1 first (fun time bound => (history time bound).symm)
      particle.symm sharedBound secondMember firstMember member, member.2⟩

end
end Boltzmann.Molecule
