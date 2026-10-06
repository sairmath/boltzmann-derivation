module

public import Boltzmann.Statistical.ConfigurationAppend
public import Boltzmann.HardSphere.Trajectory

/-!
# Original particle readers for configurationwise trajectory concatenation

The trajectory wrapper reuses the existing configuration concatenation at
each actual time. Its original particles are `Fin (leftCount+rightCount)`,
with the existing `castAdd` and `natAdd` embeddings. Every reader, continuity
predicate and outgoing limit below is transported by literal function
equality. No collision-time separation, non-overlap or admissibility is
assumed or concluded in this foundational module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- Concatenate the two original configurations at each actual time using
the existing native configuration operation and its fixed block order. -/
def toyAppendTrajectory {d leftCount rightCount : ℕ}
    (left : RawTrajectory d leftCount) (right : RawTrajectory d rightCount) :
    RawTrajectory d (leftCount + rightCount) :=
  fun time => Statistical.appendConfiguration (left time) (right time)

variable {d leftCount rightCount : ℕ}
    (left : RawTrajectory d leftCount) (right : RawTrajectory d rightCount)

/-- The original left particle has the identical phase at every time. -/
@[simp] theorem toyAppendTrajectory_castAdd (time : ℝ≥0) (particle : Fin leftCount) :
    toyAppendTrajectory left right time (Fin.castAdd rightCount particle) = left time particle :=
  Statistical.appendConfiguration_castAdd (left time) (right time) particle

/-- The original right particle has the identical phase at every time. -/
@[simp] theorem toyAppendTrajectory_natAdd (time : ℝ≥0) (particle : Fin rightCount) :
    toyAppendTrajectory left right time (Fin.natAdd leftCount particle) = right time particle :=
  Statistical.appendConfiguration_natAdd (left time) (right time) particle

/-- Equality of the original left position reader as a whole time function. -/
@[simp] theorem toyAppendTrajectory_position_castAdd (particle : Fin leftCount) :
    trajectoryPosition (toyAppendTrajectory left right) (Fin.castAdd rightCount particle) =
      trajectoryPosition left particle := by
  funext time
  exact congrArg Boltzmann.position (toyAppendTrajectory_castAdd left right time particle)

/-- Equality of the original right position reader as a whole time function. -/
@[simp] theorem toyAppendTrajectory_position_natAdd (particle : Fin rightCount) :
    trajectoryPosition (toyAppendTrajectory left right) (Fin.natAdd leftCount particle) =
      trajectoryPosition right particle := by
  funext time
  exact congrArg Boltzmann.position (toyAppendTrajectory_natAdd left right time particle)

/-- Equality of the original left velocity reader as a whole time function. -/
@[simp] theorem toyAppendTrajectory_velocity_castAdd (particle : Fin leftCount) :
    trajectoryVelocity (toyAppendTrajectory left right) (Fin.castAdd rightCount particle) =
      trajectoryVelocity left particle := by
  funext time
  exact congrArg Boltzmann.velocity (toyAppendTrajectory_castAdd left right time particle)

/-- Equality of the original right velocity reader as a whole time function. -/
@[simp] theorem toyAppendTrajectory_velocity_natAdd (particle : Fin rightCount) :
    trajectoryVelocity (toyAppendTrajectory left right) (Fin.natAdd leftCount particle) =
      trajectoryVelocity right particle := by
  funext time
  exact congrArg Boltzmann.velocity (toyAppendTrajectory_natAdd left right time particle)

/-- The original left particle retains position continuity, velocity
continuity and the incoming left-continuity convention, at every time. -/
theorem toyAppendTrajectory_continuity_castAdd (particle : Fin leftCount) (time : ℝ≥0) :
    (PositionContinuousAt (toyAppendTrajectory left right) (Fin.castAdd rightCount particle) time ↔
      PositionContinuousAt left particle time) ∧
    (VelocityContinuousAt (toyAppendTrajectory left right) (Fin.castAdd rightCount particle) time ↔
      VelocityContinuousAt left particle time) ∧
    (VelocityLeftContinuousAt (toyAppendTrajectory left right) (Fin.castAdd rightCount particle) time ↔
      VelocityLeftContinuousAt left particle time) := by
  simp only [PositionContinuousAt, VelocityContinuousAt, VelocityLeftContinuousAt,
    toyAppendTrajectory_position_castAdd, toyAppendTrajectory_velocity_castAdd, iff_self, and_self]

/-- The same three native continuity predicates are unchanged for each
original right particle, including at time zero. -/
theorem toyAppendTrajectory_continuity_natAdd (particle : Fin rightCount) (time : ℝ≥0) :
    (PositionContinuousAt (toyAppendTrajectory left right) (Fin.natAdd leftCount particle) time ↔
      PositionContinuousAt right particle time) ∧
    (VelocityContinuousAt (toyAppendTrajectory left right) (Fin.natAdd leftCount particle) time ↔
      VelocityContinuousAt right particle time) ∧
    (VelocityLeftContinuousAt (toyAppendTrajectory left right) (Fin.natAdd leftCount particle) time ↔
      VelocityLeftContinuousAt right particle time) := by
  simp only [PositionContinuousAt, VelocityContinuousAt, VelocityLeftContinuousAt,
    toyAppendTrajectory_position_natAdd, toyAppendTrajectory_velocity_natAdd, iff_self, and_self]

/-- An actual left particle has a velocity jump exactly when its original
velocity reader has that jump. -/
@[simp] theorem toyAppendTrajectory_discontinuous_castAdd
    (particle : Fin leftCount) (time : ℝ≥0) :
    VelocityDiscontinuousAt (toyAppendTrajectory left right) (Fin.castAdd rightCount particle) time ↔
      VelocityDiscontinuousAt left particle time :=
  not_congr (toyAppendTrajectory_continuity_castAdd left right particle time).2.1

/-- The corresponding jump equivalence for the actual right particle. -/
@[simp] theorem toyAppendTrajectory_discontinuous_natAdd
    (particle : Fin rightCount) (time : ℝ≥0) :
    VelocityDiscontinuousAt (toyAppendTrajectory left right) (Fin.natAdd leftCount particle) time ↔
      VelocityDiscontinuousAt right particle time :=
  not_congr (toyAppendTrajectory_continuity_natAdd left right particle time).2.1

/-- The original right-filter velocity limit is unchanged for a left
particle. No nontriviality or uniqueness conclusion is needed for transport. -/
theorem toyAppendTrajectory_outgoingVelocity_castAdd (particle : Fin leftCount)
    (time : ℝ≥0) (outgoing : Velocity d) :
    HasOutgoingVelocityAt (toyAppendTrajectory left right) (Fin.castAdd rightCount particle)
        time outgoing ↔ HasOutgoingVelocityAt left particle time outgoing := by
  simp only [HasOutgoingVelocityAt, toyAppendTrajectory_velocity_castAdd]

/-- The original right-filter velocity limit is unchanged for a right particle. -/
theorem toyAppendTrajectory_outgoingVelocity_natAdd (particle : Fin rightCount)
    (time : ℝ≥0) (outgoing : Velocity d) :
    HasOutgoingVelocityAt (toyAppendTrajectory left right) (Fin.natAdd leftCount particle)
        time outgoing ↔ HasOutgoingVelocityAt right particle time outgoing := by
  simp only [HasOutgoingVelocityAt, toyAppendTrajectory_velocity_natAdd]

/-- The full joint outgoing phase limit retains the two actual original
left labels in their original order. -/
theorem toyAppendTrajectory_outgoingPhasePair_castAdd (first second : Fin leftCount)
    (time : ℝ≥0) (outgoing : PhasePoint d × PhasePoint d) :
    HasOutgoingPhasePairAt (toyAppendTrajectory left right)
        (Fin.castAdd rightCount first) (Fin.castAdd rightCount second) time outgoing ↔
      HasOutgoingPhasePairAt left first second time outgoing := by
  simp only [HasOutgoingPhasePairAt, toyAppendTrajectory_castAdd]

/-- The full joint outgoing phase limit retains the two actual original
right labels in their original order. -/
theorem toyAppendTrajectory_outgoingPhasePair_natAdd (first second : Fin rightCount)
    (time : ℝ≥0) (outgoing : PhasePoint d × PhasePoint d) :
    HasOutgoingPhasePairAt (toyAppendTrajectory left right)
        (Fin.natAdd leftCount first) (Fin.natAdd leftCount second) time outgoing ↔
      HasOutgoingPhasePairAt right first second time outgoing := by
  simp only [HasOutgoingPhasePairAt, toyAppendTrajectory_natAdd]

/-- The complete native velocity-discontinuity set is exactly the union
of the two original sets. This does not assert that this union is discrete
or that its times belong to only one block. -/
theorem toyAppendTrajectory_discontinuityTimes :
    velocityDiscontinuityTimes (toyAppendTrajectory left right) =
      velocityDiscontinuityTimes left ∪ velocityDiscontinuityTimes right := by
  ext time
  constructor
  · rintro ⟨particle, hparticle⟩
    have hleft (i : Fin leftCount)
        (hi : VelocityDiscontinuousAt (toyAppendTrajectory left right)
          (Fin.castAdd rightCount i) time) :
        time ∈ velocityDiscontinuityTimes left ∪ velocityDiscontinuityTimes right :=
      Or.inl ⟨i, (toyAppendTrajectory_discontinuous_castAdd left right i time).mp hi⟩
    have hright (i : Fin rightCount)
        (hi : VelocityDiscontinuousAt (toyAppendTrajectory left right)
          (Fin.natAdd leftCount i) time) :
        time ∈ velocityDiscontinuityTimes left ∪ velocityDiscontinuityTimes right :=
      Or.inr ⟨i, (toyAppendTrajectory_discontinuous_natAdd left right i time).mp hi⟩
    exact Fin.addCases hleft hright particle hparticle
  · rintro (⟨particle, hparticle⟩ | ⟨particle, hparticle⟩)
    · exact ⟨Fin.castAdd rightCount particle,
        (toyAppendTrajectory_discontinuous_castAdd left right particle time).mpr hparticle⟩
    · exact ⟨Fin.natAdd leftCount particle,
        (toyAppendTrajectory_discontinuous_natAdd left right particle time).mpr hparticle⟩

end Boltzmann.Molecule
