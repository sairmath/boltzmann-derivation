module

public import Boltzmann.Molecule.Cutting.ToyPolygonCollisionOccurrences
public import Boltzmann.Molecule.Cutting.ToyPolygonAdmissible
public import Boltzmann.Molecule.Cutting.ToySortedParticleFreeFlight

/-!
# Exact native polygon events of each original physical rank

One common perturbation bound supplies the original collision occurrences,
their original adjacent physical ranks, and native trajectory admissibility.
Thus a specified physical rank jumps precisely at native events involving
that rank. Avoiding these events on a preconnected set gives the original
particle's free-flight law, even when other particles collide there.

All event indices, actual pair times and particle labels are unchanged.
The bound is chosen before the dimension, direction and sphere diameter.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- On the literal closed two-layer window, one original physical rank is
velocity-discontinuous exactly at a parity-correct native event whose two
actual adjacent physical ranks include it. -/
theorem toy_polygon_particle_discontinuous_iff (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (d : ℕ) (direction : Velocity d), ‖direction‖ = 1 →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∀ (rank : Fin (2 * m + 2)) (time : ℝ≥0), time ∈ Set.Icc 0 horizon →
        (VelocityDiscontinuousAt
          (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
          rank time ↔
        ∃ index : Fin 4 × Fin (2 * m + 1),
          index.2.val % 2 = index.1.val % 2 ∧
          (time : ℝ) = toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
            (toyPolygonPairFirst m index.1 index.2) (toyPolygonPairSecond m index.1 index.2) ∧
          (rank = index.2.castSucc ∨ rank = index.2.succ)) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
  obtain ⟨occurrenceBound, hoccurrenceBound, hoccurrence⟩ :=
    toy_polygon_collision_occurrence_iff_existsUnique m hm tau htau
  obtain ⟨collisionBound, hcollisionBound, hcollision⟩ :=
    toy_polygon_quadratic_collision_at_native_ranks m hm tau htau
  obtain ⟨admissibleBound, hadmissibleBound, hadmissible⟩ :=
    toy_polygon_sorted_admissible_on m hm tau htau
  refine ⟨min occurrenceBound (min collisionBound admissibleBound),
    lt_min hoccurrenceBound (lt_min hcollisionBound hadmissibleBound), ?_⟩
  intro u hu d direction hunit epsilon hepsilon rank time htime
  let Y := fun label => X label + u * V label ^ 2
  let gamma := toySortedRodTrajectory direction epsilon Y V
  change VelocityDiscontinuousAt gamma rank time ↔
    ∃ index : Fin 4 × Fin (2 * m + 1), index.2.val % 2 = index.1.val % 2 ∧
      (time : ℝ) = toyAffineCrossingTime Y V (toyPolygonPairFirst m index.1 index.2)
        (toyPolygonPairSecond m index.1 index.2) ∧
      (rank = index.2.castSucc ∨ rank = index.2.succ)
  have huOccurrence : u ∈ Set.Ioc 0 occurrenceBound :=
    ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huCollision : u ∈ Set.Ioc 0 collisionBound :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have huAdmissible : u ∈ Set.Ioc 0 admissibleBound :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  constructor
  · intro hjump
    have hevent : CollisionAt epsilon gamma time :=
      (hadmissible u huAdmissible d direction epsilon hunit hepsilon).collisionLaw
        htime ⟨rank, hjump⟩
    obtain ⟨index, ⟨hparity, hactualTime⟩, _⟩ :=
      (hoccurrence u huOccurrence d direction hunit epsilon hepsilon time).mp ⟨htime, hevent⟩
    have hnative := hcollision u huCollision d direction hunit epsilon hepsilon
      index.1 index.2 hparity time hactualTime
    exact ⟨index, hparity, hactualTime, (hnative.discontinuities.only rank).mp hjump⟩
  · rintro ⟨index, hparity, hactualTime, hrank⟩
    have hnative := hcollision u huCollision d direction hunit epsilon hepsilon
      index.1 index.2 hparity time hactualTime
    exact (hnative.discontinuities.only rank).mpr hrank

/-- Avoiding precisely the native events involving this physical rank
on a preconnected subset of the original window yields its exact original
free-flight law. Events involving only other ranks remain allowed. -/
theorem toy_polygon_particle_freeFlight_of_avoids_events (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (d : ℕ) (direction : Velocity d), ‖direction‖ = 1 →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∀ (rank : Fin (2 * m + 2)) (S : Set ℝ≥0), IsPreconnected S →
        S ⊆ Set.Icc 0 horizon →
        (∀ index : Fin 4 × Fin (2 * m + 1), index.2.val % 2 = index.1.val % 2 →
          (rank = index.2.castSucc ∨ rank = index.2.succ) →
          ∀ time ∈ S, (time : ℝ) ≠
            toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1 index.2) (toyPolygonPairSecond m index.1 index.2)) →
        ParticleFreeFlightOn
          (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
          rank S := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  obtain ⟨eta, heta, hevents⟩ := toy_polygon_particle_discontinuous_iff m hm tau htau
  refine ⟨eta, heta, ?_⟩
  intro u hu d direction hunit epsilon hepsilon rank S hS hwindow havoid
  have hdirection : direction ≠ 0 := by
    intro hzero
    simp only [hzero, norm_zero, zero_ne_one] at hunit
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩
      (by omega) tau htau
    push_cast at h
    exact h
  apply toySortedRodTrajectory_freeFlightOn_of_particle_continuous direction hdirection epsilon
    (fun label => X label + u * V label ^ 2) V hV rank hS
  intro time htime
  by_contra hjump
  obtain ⟨index, hparity, hactualTime, hrank⟩ :=
    (hevents u hu d direction hunit epsilon hepsilon rank time (hwindow htime)).mp hjump
  exact havoid index hparity hrank time htime hactualTime

end Boltzmann.Molecule
