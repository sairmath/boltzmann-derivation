module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppend
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Admissibility for native configurationwise trajectory concatenation

The original particle embeddings preserve the full incoming phase and joint
outgoing phase limit. A collision transfers when every particle in the other
block is velocity-continuous at that actual time; consequently the appended
trajectory still has exactly the original two discontinuous particles.

The final theorem assumes finite actual event sets on the selected time set
and disjointness of these two sets. It concludes the existing local
admissibility predicate, without asserting spatial non-overlap or constructing
any source molecule or associated reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

variable {d leftCount rightCount : ℕ}
    (left : RawTrajectory d leftCount) (right : RawTrajectory d rightCount)

/-- An actual left-block collision remains the same ordered collision under
its native particle embedding if all right-block velocities are continuous. -/
theorem toyAppendTrajectory_collision_castAdd
    {epsilon : ℝ} {time : ℝ≥0} {first second : Fin leftCount} {normal : Velocity d}
    (hcollision : CollisionAtPair epsilon left time first second normal)
    (hother : ∀ particle : Fin rightCount, VelocityContinuousAt right particle time) :
    CollisionAtPair epsilon (toyAppendTrajectory left right) time
      (Fin.castAdd rightCount first) (Fin.castAdd rightCount second) normal := by
  have hdistinct : Fin.castAdd rightCount first ≠ Fin.castAdd rightCount second := by
    simpa only [ne_eq, Fin.castAdd_inj] using hcollision.discontinuities.distinct
  refine ⟨?_, ⟨hdistinct, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨hdistinct, by simpa only [toyAppendTrajectory_castAdd] using hcollision.precollisional.2⟩
  · exact (toyAppendTrajectory_discontinuous_castAdd left right first time).mpr
      hcollision.discontinuities.first
  · exact (toyAppendTrajectory_discontinuous_castAdd left right second time).mpr
      hcollision.discontinuities.second
  · intro particle
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · simpa only [toyAppendTrajectory_discontinuous_castAdd, Fin.castAdd_inj] using
        hcollision.discontinuities.only i
    · have hfirst : Fin.natAdd leftCount i ≠ Fin.castAdd rightCount first := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      have hsecond : Fin.natAdd leftCount i ≠ Fin.castAdd rightCount second := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [toyAppendTrajectory_discontinuous_natAdd]
      simp only [hfirst, hsecond, or_self, iff_false, VelocityDiscontinuousAt, not_not]
      exact hother i
  · simpa only [toyAppendTrajectory_castAdd,
      toyAppendTrajectory_outgoingPhasePair_castAdd] using hcollision.outgoing

/-- The corresponding ordered right-block collision uses the native
`natAdd` embedding and the unchanged original oriented normal. -/
theorem toyAppendTrajectory_collision_natAdd
    {epsilon : ℝ} {time : ℝ≥0} {first second : Fin rightCount} {normal : Velocity d}
    (hcollision : CollisionAtPair epsilon right time first second normal)
    (hother : ∀ particle : Fin leftCount, VelocityContinuousAt left particle time) :
    CollisionAtPair epsilon (toyAppendTrajectory left right) time
      (Fin.natAdd leftCount first) (Fin.natAdd leftCount second) normal := by
  have hinjective : Function.Injective (Fin.natAdd leftCount : Fin rightCount → _) := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd] at this
    omega
  have hdistinct : Fin.natAdd leftCount first ≠ Fin.natAdd leftCount second :=
    fun h => hcollision.discontinuities.distinct (hinjective h)
  refine ⟨?_, ⟨hdistinct, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨hdistinct, by simpa only [toyAppendTrajectory_natAdd] using hcollision.precollisional.2⟩
  · exact (toyAppendTrajectory_discontinuous_natAdd left right first time).mpr
      hcollision.discontinuities.first
  · exact (toyAppendTrajectory_discontinuous_natAdd left right second time).mpr
      hcollision.discontinuities.second
  · intro particle
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · have hfirst : Fin.castAdd rightCount i ≠ Fin.natAdd leftCount first := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      have hsecond : Fin.castAdd rightCount i ≠ Fin.natAdd leftCount second := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [toyAppendTrajectory_discontinuous_castAdd]
      simp only [hfirst, hsecond, or_self, iff_false, VelocityDiscontinuousAt, not_not]
      exact hother i
    · simpa only [toyAppendTrajectory_discontinuous_natAdd, hinjective.eq_iff] using
        hcollision.discontinuities.only i
  · simpa only [toyAppendTrajectory_natAdd,
      toyAppendTrajectory_outgoingPhasePair_natAdd] using hcollision.outgoing

/-- Concatenating two admissible trajectories with finite, disjoint actual
velocity-event sets on `times` preserves the original local admissibility
predicate. Spatial separation and non-overlap are independent requirements
and are neither assumed nor concluded here. -/
theorem toyAppendTrajectory_admissibleOn
    {epsilon : ℝ} {times : Set ℝ≥0}
    (hleft : AdmissibleTrajectoryOn epsilon left times)
    (hright : AdmissibleTrajectoryOn epsilon right times)
    (hfiniteLeft : (velocityDiscontinuityTimes left ∩ times).Finite)
    (hfiniteRight : (velocityDiscontinuityTimes right ∩ times).Finite)
    (hdisjoint : Disjoint (velocityDiscontinuityTimes left ∩ times)
      (velocityDiscontinuityTimes right ∩ times)) :
    AdmissibleTrajectoryOn epsilon (toyAppendTrajectory left right) times := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro particle
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · simpa only [PiecewiseAffineParticleOn, ParticleFreeFlightOn,
        toyAppendTrajectory_position_castAdd, toyAppendTrajectory_velocity_castAdd] using
        hleft.piecewiseAffine i
    · simpa only [PiecewiseAffineParticleOn, ParticleFreeFlightOn,
        toyAppendTrajectory_position_natAdd, toyAppendTrajectory_velocity_natAdd] using
        hright.piecewiseAffine i
  · intro particle
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · simpa only [toyAppendTrajectory_position_castAdd] using hleft.positionContinuous i
    · simpa only [toyAppendTrajectory_position_natAdd] using hright.positionContinuous i
  · intro particle
    refine Fin.addCases (fun i => ?_) (fun i => ?_) particle
    · simpa only [toyAppendTrajectory_velocity_castAdd] using hleft.velocityLeftContinuous i
    · simpa only [toyAppendTrajectory_velocity_natAdd] using hright.velocityLeftContinuous i
  · rw [toyAppendTrajectory_discontinuityTimes, Set.union_inter_distrib_right]
    exact (hfiniteLeft.union hfiniteRight).isDiscrete
  · intro time htime hevent
    rw [toyAppendTrajectory_discontinuityTimes] at hevent
    rcases hevent with hleftEvent | hrightEvent
    · obtain ⟨first, second, normal, hcollision⟩ := hleft.collisionLaw htime hleftEvent
      refine ⟨Fin.castAdd rightCount first, Fin.castAdd rightCount second, normal,
        toyAppendTrajectory_collision_castAdd left right hcollision ?_⟩
      intro particle
      by_contra hnot
      exact Set.disjoint_left.mp hdisjoint ⟨hleftEvent, htime⟩ ⟨⟨particle, hnot⟩, htime⟩
    · obtain ⟨first, second, normal, hcollision⟩ := hright.collisionLaw htime hrightEvent
      refine ⟨Fin.natAdd leftCount first, Fin.natAdd leftCount second, normal,
        toyAppendTrajectory_collision_natAdd left right hcollision ?_⟩
      intro particle
      by_contra hnot
      exact Set.disjoint_left.mp hdisjoint ⟨⟨particle, hnot⟩, htime⟩ ⟨hrightEvent, htime⟩

end Boltzmann.Molecule
