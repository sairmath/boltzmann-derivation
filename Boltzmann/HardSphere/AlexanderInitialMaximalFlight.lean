module

public import Boltzmann.HardSphere.AlexanderIncomingMaximalFlight

/-!
# Actual initial maximal flights, including a zero-time collision

If a particle has no collision strictly before `b`, its actual history on
`[0,b]` lies in one unique global maximal piece. For `b > 0`, the no-event
condition includes zero and gives actual velocity continuity at zero; the
pointwise physical flight law and left continuity keep the incoming value
at `b`. For `b = 0`, no collision-free or positive-duration premise is used:
the unique piece containing the actual initial phase supplies the bottom
approach by the source's explicit zero-time convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Set
open scoped NNReal

/-- The whole actual initial history up to a first event, or up to an
event-free observation, belongs to one unique genuine maximal piece.
The endpoint `b` itself may be a collision, including at zero. -/
theorem alexander_existsUnique_initial_maximalFlight
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {horizon b : ℝ≥0}
    (admissible : AdmissibleTrajectory ε γ) (freeFlight : FreeFlightTrajectory ε γ)
    (particle : Fin N) (within : b ≤ horizon)
    (none : ∀ t < b, ¬ ParticleCollisionAt ε γ particle t) :
    ∃! piece : MaximalTrajectoryLinearPiece γ horizon,
      piece.1.particle = particle ∧ Icc 0 b ⊆ piece.1.times ∧
        piece.1.ApproachesTimeFromSide .bottom b := by
  by_cases atZero : b = 0
  · subst b
    obtain ⟨piece, owner, member⟩ :=
      alexander_exists_maximalTrajectoryLinearPiece_at γ horizon particle 0 within
    refine ⟨piece, ⟨owner, ?_, Or.inr ⟨rfl, member⟩⟩, ?_⟩
    · intro t between
      have equal : t = 0 := le_antisymm between.2 zero_le
      exact equal.symm ▸ member
    · intro other condition
      exact maximalTrajectoryLinearPiece_eq_of_mem other piece
        (condition.1.trans owner.symm) (condition.2.1 ⟨le_rfl, le_rfl⟩) member
  · have positive : 0 < b := lt_of_le_of_ne zero_le (Ne.symm atZero)
    have gap : ParticleCollisionFreeInterval ε γ particle 0 b :=
      ⟨positive, Set.disjoint_left.mpr (fun t between collision => none t between.2 collision)⟩
    have flight := (freeFlight particle gap).alexander_Icc positive
      (admissible.positionContinuous particle) (admissible.velocityLeftContinuous particle b)
      (admissible.alexander_velocityContinuousAt_of_no_particleCollision particle 0 (none 0 positive))
    obtain ⟨piece, ⟨owner, contains⟩, unique⟩ :=
      alexander_existsUnique_maximalPiece_of_Icc_flight flight positive.le within
    have sides := piece.1.alexander_approaches_of_Ioc_subset positive
      (fun _ between => contains ⟨between.1.le, between.2⟩)
    exact ⟨piece, ⟨owner, contains, sides.2⟩,
      fun other condition => unique other ⟨condition.1, condition.2.1⟩⟩

end Boltzmann.Molecule
