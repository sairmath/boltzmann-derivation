module

public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonTrajectory
public import Boltzmann.Molecule.Cutting.ToySortedParticleFreeFlight

/-!
# Actual particle regularity of the complete separated trajectory

The original position paths are globally continuous and their original
velocities obey the incoming left-continuity convention. On any connected
time set, continuity of a specified particle's own velocity implies its
actual free-flight law. Both facts use the actual native block embeddings
and the literal constant translation. Other particles may collide in the
same time set. No reduction, event schedule, or endpoint avoidance is an
assumption of these regularity results.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

private theorem polygon_velocity_injective (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    Function.Injective (fun label => (c / tau) * Real.sin (angle label)) := by
  have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩
    (by omega) tau htau
  push_cast at h
  exact h

private theorem pair_velocity_injective : Function.Injective (![1, -1] : Fin 2 → ℝ) := by
  intro first second heq
  fin_cases first <;> fin_cases second <;> simp_all <;> linarith

/-- Every original particle of the complete separated trajectory has a
globally continuous position and the actual incoming left-continuous
velocity at every original nonnegative time. -/
theorem toySeparatedPolygonTrajectory_position_velocity_regular
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) (u epsilon : ℝ)
    (particle : Fin ((2 * m + 2) + 2)) :
    Continuous (trajectoryPosition (toySeparatedPolygonTrajectory m tau u epsilon) particle) ∧
      ∀ time : ℝ≥0,
        VelocityLeftContinuousAt (toySeparatedPolygonTrajectory m tau u epsilon) particle time := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let direction : Velocity 3 := EuclideanSpace.single (0 : Fin 3) 1
  let shift : Position 3 := (2 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1
  let core := toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V
  let pair := toySortedRodTrajectory direction epsilon ![-tStar, tStar] ![1, -1]
  let tail := toyTrajectoryTranslate shift pair
  change Continuous (trajectoryPosition (toyAppendTrajectory core tail) particle) ∧
    ∀ time : ℝ≥0, VelocityLeftContinuousAt (toyAppendTrajectory core tail) particle time
  have hV : Function.Injective V := polygon_velocity_injective m hm tau htau
  have hleft (rank : Fin (2 * m + 2)) :
      Continuous (trajectoryPosition (toyAppendTrajectory core tail) (Fin.castAdd 2 rank)) ∧
        ∀ time : ℝ≥0,
          VelocityLeftContinuousAt (toyAppendTrajectory core tail) (Fin.castAdd 2 rank) time := by
    rw [toyAppendTrajectory_position_castAdd]
    refine ⟨toySortedRodTrajectory_position_continuous direction epsilon _ V rank, ?_⟩
    intro time
    apply (toyAppendTrajectory_continuity_castAdd core tail rank time).2.2.mpr
    exact toySortedRodTrajectory_velocity_leftContinuous direction epsilon _ V hV rank time
  have hright (rank : Fin 2) :
      Continuous (trajectoryPosition (toyAppendTrajectory core tail)
        (Fin.natAdd (2 * m + 2) rank)) ∧
        ∀ time : ℝ≥0, VelocityLeftContinuousAt (toyAppendTrajectory core tail)
          (Fin.natAdd (2 * m + 2) rank) time := by
    rw [toyAppendTrajectory_position_natAdd]
    constructor
    · exact (toySortedRodTrajectory_position_continuous direction epsilon
        ![-tStar, tStar] ![1, -1] rank).add_const shift
    · intro time
      apply (toyAppendTrajectory_continuity_natAdd core tail rank time).2.2.mpr
      exact toySortedRodTrajectory_velocity_leftContinuous direction epsilon
        ![-tStar, tStar] ![1, -1] pair_velocity_injective rank time
  exact Fin.addCases hleft hright particle

/-- A specified original particle of the complete trajectory is in actual
free flight on any preconnected time set where its own velocity is
continuous. The hypothesis permits all unrelated original collisions. -/
theorem toySeparatedPolygonTrajectory_freeFlightOn_of_particle_continuous
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) (u epsilon : ℝ)
    (particle : Fin ((2 * m + 2) + 2)) {times : Set ℝ≥0}
    (hconnected : IsPreconnected times)
    (hcontinuous : ∀ time ∈ times,
      VelocityContinuousAt (toySeparatedPolygonTrajectory m tau u epsilon) particle time) :
    ParticleFreeFlightOn (toySeparatedPolygonTrajectory m tau u epsilon) particle times := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let direction : Velocity 3 := EuclideanSpace.single (0 : Fin 3) 1
  let shift : Position 3 := (2 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1
  let core := toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V
  let pair := toySortedRodTrajectory direction epsilon ![-tStar, tStar] ![1, -1]
  let tail := toyTrajectoryTranslate shift pair
  have hV : Function.Injective V := polygon_velocity_injective m hm tau htau
  have hunit : ‖direction‖ = 1 := by simp [direction]
  have hdir : direction ≠ 0 := by intro hzero; simp [hzero] at hunit
  change ParticleFreeFlightOn (toyAppendTrajectory core tail) particle times
  change ∀ time ∈ times, VelocityContinuousAt (toyAppendTrajectory core tail) particle time
    at hcontinuous
  have hleft (rank : Fin (2 * m + 2))
      (hcont : ∀ time ∈ times,
        VelocityContinuousAt (toyAppendTrajectory core tail) (Fin.castAdd 2 rank) time) :
      ParticleFreeFlightOn (toyAppendTrajectory core tail) (Fin.castAdd 2 rank) times := by
    have hflight := toySortedRodTrajectory_freeFlightOn_of_particle_continuous
      direction hdir epsilon (fun label => X label + u * V label ^ 2) V hV rank hconnected
      (fun time ht => (toyAppendTrajectory_continuity_castAdd core tail rank time).2.1.mp
        (hcont time ht))
    simpa only [ParticleFreeFlightOn, toyAppendTrajectory_position_castAdd,
      toyAppendTrajectory_velocity_castAdd] using hflight
  have hright (rank : Fin 2)
      (hcont : ∀ time ∈ times, VelocityContinuousAt (toyAppendTrajectory core tail)
        (Fin.natAdd (2 * m + 2) rank) time) :
      ParticleFreeFlightOn (toyAppendTrajectory core tail) (Fin.natAdd (2 * m + 2) rank) times := by
    have hflight := toySortedRodTrajectory_freeFlightOn_of_particle_continuous
      direction hdir epsilon ![-tStar, tStar] ![1, -1] pair_velocity_injective rank hconnected
      (fun time ht => (toyAppendTrajectory_continuity_natAdd core tail rank time).2.1.mp
        (hcont time ht))
    have htranslated := (toyTrajectoryTranslate_freeFlight_iff shift pair rank times).mpr hflight
    simpa only [ParticleFreeFlightOn, toyAppendTrajectory_position_natAdd,
      toyAppendTrajectory_velocity_natAdd] using htranslated
  exact Fin.addCases hleft hright particle hcontinuous

end Boltzmann.Molecule
