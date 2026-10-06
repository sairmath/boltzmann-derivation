module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppendAdmissible

/-!
# Actual collision occurrences of concatenated trajectories

An occurrence is the original NNReal event time, together with its original
closed-window collision witness. Disjointness of the two actual velocity
event sets ensures that a collision in one block has no discontinuous
particle in the other. The explicit time-preserving map is bijective by
the original block collision laws and actual discontinuity-set union.
No cardinality or spatial-separation argument supplies this equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d leftCount rightCount : ℕ}
    (left : RawTrajectory d leftCount) (right : RawTrajectory d rightCount)
    (epsilon : ℝ) (horizon : ℝ≥0)
    (hleft : AdmissibleTrajectoryOn epsilon left (Set.Icc 0 horizon))
    (hright : AdmissibleTrajectoryOn epsilon right (Set.Icc 0 horizon))
    (hdisjoint : Disjoint (velocityDiscontinuityTimes left ∩ Set.Icc 0 horizon)
      (velocityDiscontinuityTimes right ∩ Set.Icc 0 horizon))

private def append_left_occurrence
    (event : CollisionOccurrenceOn epsilon left horizon) :
    CollisionOccurrenceOn epsilon (toyAppendTrajectory left right) horizon := by
  refine ⟨event.1, event.2.1, ?_⟩
  obtain ⟨first, second, normal, hcollision⟩ := event.2.2
  refine ⟨Fin.castAdd rightCount first, Fin.castAdd rightCount second, normal,
    toyAppendTrajectory_collision_castAdd left right hcollision ?_⟩
  intro particle
  by_contra hnot
  exact Set.disjoint_left.mp hdisjoint
    ⟨⟨first, hcollision.discontinuities.first⟩, event.2.1⟩
    ⟨⟨particle, hnot⟩, event.2.1⟩

private def append_right_occurrence
    (event : CollisionOccurrenceOn epsilon right horizon) :
    CollisionOccurrenceOn epsilon (toyAppendTrajectory left right) horizon := by
  refine ⟨event.1, event.2.1, ?_⟩
  obtain ⟨first, second, normal, hcollision⟩ := event.2.2
  refine ⟨Fin.natAdd leftCount first, Fin.natAdd leftCount second, normal,
    toyAppendTrajectory_collision_natAdd left right hcollision ?_⟩
  intro particle
  by_contra hnot
  exact Set.disjoint_left.mp hdisjoint
    ⟨⟨particle, hnot⟩, event.2.1⟩
    ⟨⟨first, hcollision.discontinuities.first⟩, event.2.1⟩

/-- The actual original collision occurrences of two admissible blocks,
whose actual velocity events in the closed window are disjoint, identify
bijectively with those of their native appended trajectory. -/
def toyAppendTrajectory_collisionOccurrenceEquiv :
    (CollisionOccurrenceOn epsilon left horizon ⊕
      CollisionOccurrenceOn epsilon right horizon) ≃
      CollisionOccurrenceOn epsilon (toyAppendTrajectory left right) horizon := by
  let forward := Sum.elim
    (append_left_occurrence left right epsilon horizon hdisjoint)
    (append_right_occurrence left right epsilon horizon hdisjoint)
  apply Equiv.ofBijective forward
  constructor
  · intro first second heq
    rcases first with first | first <;> rcases second with second | second
    · have htime : first.1 = second.1 := congrArg (fun e : CollisionOccurrenceOn epsilon (toyAppendTrajectory left right) horizon => e.1) heq
      exact congrArg Sum.inl (Subtype.ext htime)
    · have htime : first.1 = second.1 := congrArg (fun e : CollisionOccurrenceOn epsilon (toyAppendTrajectory left right) horizon => e.1) heq
      exfalso
      apply Set.disjoint_left.mp hdisjoint
        ⟨collisionTimes_subset_velocityDiscontinuityTimes first.2.2, first.2.1⟩
      rw [htime]
      exact ⟨collisionTimes_subset_velocityDiscontinuityTimes second.2.2, second.2.1⟩
    · have htime : second.1 = first.1 := (congrArg (fun e : CollisionOccurrenceOn epsilon (toyAppendTrajectory left right) horizon => e.1) heq).symm
      exfalso
      apply Set.disjoint_left.mp hdisjoint
        ⟨collisionTimes_subset_velocityDiscontinuityTimes second.2.2, second.2.1⟩
      rw [htime]
      exact ⟨collisionTimes_subset_velocityDiscontinuityTimes first.2.2, first.2.1⟩
    · have htime : first.1 = second.1 := congrArg (fun e : CollisionOccurrenceOn epsilon (toyAppendTrajectory left right) horizon => e.1) heq
      exact congrArg Sum.inr (Subtype.ext htime)
  · intro event
    have hjump := collisionTimes_subset_velocityDiscontinuityTimes event.2.2
    rw [toyAppendTrajectory_discontinuityTimes] at hjump
    rcases hjump with hjump | hjump
    · exact ⟨Sum.inl ⟨event.1, event.2.1, hleft.collisionLaw event.2.1 hjump⟩,
        Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨event.1, event.2.1, hright.collisionLaw event.2.1 hjump⟩,
        Subtype.ext rfl⟩

/-- A left-block event keeps its original NNReal time. -/
@[simp] theorem toyAppendTrajectory_collisionOccurrenceEquiv_inl_time
    (event : CollisionOccurrenceOn epsilon left horizon) :
    (toyAppendTrajectory_collisionOccurrenceEquiv left right epsilon horizon
      hleft hright hdisjoint (Sum.inl event)).time = event.time := rfl

/-- A right-block event keeps its original NNReal time. -/
@[simp] theorem toyAppendTrajectory_collisionOccurrenceEquiv_inr_time
    (event : CollisionOccurrenceOn epsilon right horizon) :
    (toyAppendTrajectory_collisionOccurrenceEquiv left right epsilon horizon
      hleft hright hdisjoint (Sum.inr event)).time = event.time := rfl

end

end Boltzmann.Molecule
