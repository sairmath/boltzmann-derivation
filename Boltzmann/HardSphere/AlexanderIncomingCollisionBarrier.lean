module

public import Boltzmann.HardSphere.AlexanderIncomingMaximalFlight

/-!
# A genuine incoming collision is a one-sided barrier to free flight

An order-connected physical flight approaching a participating collision
from below cannot contain any later time. Otherwise its actual constant
velocity would extend across a neighborhood of the collision, contradicting
the genuine velocity discontinuity. The incoming zero-time convention is
included. Consequently any top approach of that same flight must be at a
strictly earlier time. No collision count or realization premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Set

/-- An actual incoming collision bounds every time of the same free-flight
piece from above, including the initial collision at zero. -/
theorem TrajectoryLinearPiece.alexander_times_le_incoming_collision
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T t : ℝ≥0}
    (piece : TrajectoryLinearPiece γ T)
    (collision : ParticleParticipatesInCollisionAt ε γ t piece.particle)
    (incoming : piece.ApproachesTimeFromSide .bottom t) : piece.times ⊆ Iic t := by
  intro later laterMem
  by_contra notBefore
  have laterTime : t < later := lt_of_not_ge notBefore
  apply piece.not_participates_of_times_mem_nhds _ collision
  rcases incoming with approached | ⟨zero, atZero⟩
  · have nonempty : (piece.times ∩ Iio t).Nonempty := by
      by_contra empty
      rw [Set.not_nonempty_iff_eq_empty.mp empty, closure_empty] at approached
      exact Set.notMem_empty _ approached
    obtain ⟨earlier, earlierMem, earlierTime⟩ := nonempty
    exact Filter.mem_of_superset (Ioo_mem_nhds earlierTime laterTime)
      (fun _ between => piece.ordConnected.out earlierMem laterMem
        ⟨between.1.le, between.2.le⟩)
  · subst t
    exact Filter.mem_of_superset (isOpen_Iio.mem_nhds laterTime)
      (fun _ before => piece.ordConnected.out atZero laterMem ⟨zero_le, before.le⟩)

/-- Any outgoing temporal approach of a flight is strictly earlier than
its genuine incoming collision; equality and reversed order are impossible. -/
theorem TrajectoryLinearPiece.alexander_top_lt_incoming_collision
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T a b : ℝ≥0}
    (piece : TrajectoryLinearPiece γ T)
    (collision : ParticleParticipatesInCollisionAt ε γ a piece.particle)
    (incoming : piece.ApproachesTimeFromSide .bottom a)
    (outgoing : piece.ApproachesTimeFromSide .top b) : b < a := by
  obtain ⟨later, member, after⟩ := piece.exists_lt_of_approaches_top outgoing
  exact after.trans_le (piece.alexander_times_le_incoming_collision collision incoming member)

end Boltzmann.Molecule
