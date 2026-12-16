module

public import Boltzmann.Molecule.TrajectoryPieceClosedHistoryCarrier

/-!
# Temporal side germs preserved by exact closed-history carriers

Equal carriers inside a closed history preserve every incoming germ up to
and including its endpoint, with the explicit zero-time membership branch.
Outgoing germs are preserved strictly before the endpoint. No outgoing
continuation agreement is inferred at the endpoint itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TrajectoryLinearPiece
open Classical Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d N : ℕ} {gamma delta : RawTrajectory d N}
variable {firstHorizon secondHorizon cutoff time : ℝ≥0}
variable (first : TrajectoryLinearPiece gamma firstHorizon)
variable (second : TrajectoryLinearPiece delta secondHorizon)
variable (carrier : first.times ∩ Icc 0 cutoff = second.times ∩ Icc 0 cutoff)

include carrier in
/-- Equal complete closed-history carriers preserve incoming germs at all
times through the endpoint, including the literal membership convention at
zero. No phase, particle or admissibility premise is needed. -/
theorem approaches_bottom_iff_of_closedHistory_carrier_eq (bounded : time ≤ cutoff) :
    first.ApproachesTimeFromSide .bottom time ↔ second.ApproachesTimeFromSide .bottom time := by
  have past : first.times ∩ Iio time = second.times ∩ Iio time := by
    ext point
    constructor
    · rintro ⟨member, before⟩
      have inside : point ∈ first.times ∩ Icc 0 cutoff := ⟨member, zero_le, before.le.trans bounded⟩
      exact ⟨(carrier ▸ inside).1, before⟩
    · rintro ⟨member, before⟩
      have inside : point ∈ second.times ∩ Icc 0 cutoff := ⟨member, zero_le, before.le.trans bounded⟩
      exact ⟨(carrier.symm ▸ inside).1, before⟩
  have atTime : time ∈ first.times ↔ time ∈ second.times := by
    constructor
    · intro member
      have inside : time ∈ first.times ∩ Icc 0 cutoff := ⟨member, zero_le, bounded⟩
      exact (carrier ▸ inside).1
    · intro member
      have inside : time ∈ second.times ∩ Icc 0 cutoff := ⟨member, zero_le, bounded⟩
      exact (carrier.symm ▸ inside).1
  change (time ∈ closure (first.times ∩ Iio time) ∨ (time = 0 ∧ time ∈ first.times)) ↔
    (time ∈ closure (second.times ∩ Iio time) ∨ (time = 0 ∧ time ∈ second.times))
  rw [past, atTime]

private theorem right_closure_of_closed_carrier
    {first second : Set ℝ≥0} {cutoff time : ℝ≥0}
    (carrier : first ∩ Icc 0 cutoff = second ∩ Icc 0 cutoff) (inside : time < cutoff)
    (approaches : time ∈ closure (first ∩ Ioi time)) : time ∈ closure (second ∩ Ioi time) := by
  apply mem_closure_iff.mpr
  intro neighborhood openNeighborhood contains
  obtain ⟨point, near, member, after⟩ := mem_closure_iff.mp approaches
    (neighborhood ∩ Iio cutoff) (openNeighborhood.inter isOpen_Iio) ⟨contains, inside⟩
  have closedMember : point ∈ first ∩ Icc 0 cutoff := ⟨member, zero_le, near.2.le⟩
  exact ⟨point, near.1, (carrier ▸ closedMember).1, after⟩

include carrier in
/-- Equal complete closed-history carriers preserve outgoing germs at
every STRICTLY interior time. The proof stays inside a neighborhood below
the shared endpoint; it does not identify the two endpoint continuations. -/
theorem approaches_top_iff_of_closedHistory_carrier_eq (inside : time < cutoff) :
    first.ApproachesTimeFromSide .top time ↔ second.ApproachesTimeFromSide .top time :=
  ⟨right_closure_of_closed_carrier carrier inside,
    right_closure_of_closed_carrier carrier.symm inside⟩

end
end Boltzmann.Molecule.TrajectoryLinearPiece
