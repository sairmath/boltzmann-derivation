module

public import Boltzmann.Molecule.Cutting.ToyPolygonCollisionRanks
public import Boltzmann.Molecule.Cutting.ToyPolygonPerturbationSimplicity
public import Boltzmann.Molecule.Cutting.ToyPolygonWindowPairs

/-!
# Actual polygon collision occurrences and their original native indices

The original collision occurrence records a nonnegative time in the closed
horizon. Every such collision time of the actual sorted path comes from one
unique parity-correct original `(group, atom)`. The witness is extracted
from the actual velocity discontinuity and original affine pair crossing;
the converse uses the proved collision law at the original native ranks.

The perturbation bound precedes dimension, direction and particle diameter.
No candidate-molecule atom identification or segment reduction is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- For one common small positive perturbation, the original collision
occurrence condition at every actual nonnegative time is equivalent to its
being the exact perturbed pair time of one unique original native index.
The horizon is literally `2 * tau`, and the bound is independent of the
subsequently chosen unit direction and positive sphere diameter. -/
theorem toy_polygon_collision_occurrence_iff_existsUnique (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (d : ℕ) (direction : Velocity d), ‖direction‖ = 1 →
      ∀ epsilon : ℝ, 0 < epsilon → ∀ time : ℝ≥0,
        (time ∈ Set.Icc 0 horizon ∧ CollisionAt epsilon
          (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
          time) ↔
        ∃! index : Fin 4 × Fin (2 * m + 1),
          index.2.val % 2 = index.1.val % 2 ∧
            (time : ℝ) = toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1 index.2) (toyPolygonPairSecond m index.1 index.2) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
  obtain ⟨windowBound, hwindowBound, hwindow⟩ :=
    toy_polygon_quadratic_window_stability m hm tau htau
  obtain ⟨distinctBound, hdistinctBound, hdistinct⟩ :=
    toyPolygonPair_quadratic_native_times_distinct m hm tau htau
  obtain ⟨collisionBound, hcollisionBound, hcollision⟩ :=
    toy_polygon_quadratic_collision_at_native_ranks m hm tau htau
  refine ⟨min windowBound (min distinctBound collisionBound),
    lt_min hwindowBound (lt_min hdistinctBound hcollisionBound), ?_⟩
  intro u hu d direction hunit epsilon hepsilon time
  let Y := fun label => X label + u * V label ^ 2
  let gamma := toySortedRodTrajectory direction epsilon Y V
  change (time ∈ Set.Icc 0 horizon ∧ CollisionAt epsilon gamma time) ↔
    ∃! index : Fin 4 × Fin (2 * m + 1), index.2.val % 2 = index.1.val % 2 ∧
      (time : ℝ) = toyAffineCrossingTime Y V (toyPolygonPairFirst m index.1 index.2)
        (toyPolygonPairSecond m index.1 index.2)
  have huWindow : u ∈ Set.Icc 0 windowBound := ⟨hu.1.le, hu.2.trans (min_le_left _ _)⟩
  have huDistinct : u ∈ Set.Ioc 0 distinctBound :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have huCollision : u ∈ Set.Ioc 0 collisionBound :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩
      (by omega) tau htau
    push_cast at h
    exact h
  constructor
  · intro hoccurrence
    have hdiscontinuous : time ∈ velocityDiscontinuityTimes gamma :=
      collisionTimes_subset_velocityDiscontinuityTimes hoccurrence.2
    have hcross := toySortedRodTrajectory_discontinuityTimes_subset direction epsilon Y V hV
      hdiscontinuous
    obtain ⟨first, second, horder, hposition⟩ :=
      (mem_toyAffineCrossingTimes_iff Y V hV (time : ℝ)).mp hcross
    have htime : (time : ℝ) = toyAffineCrossingTime Y V first second :=
      (toyAffineCrossingTime_eq_iff Y V first second (hV.ne horder.ne) _).mpr hposition
    have hnewMem : toyAffineCrossingTime Y V first second ∈ Set.Icc 0 (2 * tau) := by
      rw [← htime]
      exact hoccurrence.1
    have holdMem : toyAffineCrossingTime X V first second ∈ Set.Icc 0 (2 * tau) :=
      (hwindow u huWindow first second horder.ne).1.mp hnewMem
    obtain ⟨index, ⟨hparity, hpair⟩, _⟩ :=
      (toyPolygonPair_window_iff_existsUnique m hm tau htau first second horder.ne).mp holdMem
    have hnativeTime : (time : ℝ) = toyAffineCrossingTime Y V
        (toyPolygonPairFirst m index.1 index.2) (toyPolygonPairSecond m index.1 index.2) := by
      apply (toyAffineCrossingTime_eq_iff Y V _ _
        (hV.ne (toyPolygonPair_ne m index.1 index.2 hparity)) _).mpr
      rcases hpair with hordered | hswapped
      · simpa only [hordered.1, hordered.2] using hposition
      · simpa only [hswapped.1, hswapped.2] using hposition.symm
    refine ⟨index, ⟨hparity, hnativeTime⟩, ?_⟩
    intro other hother
    by_contra hne
    exact hdistinct u huDistinct other.1 index.1 other.2 index.2 hother.1 hparity hne
      (hother.2.symm.trans hnativeTime)
  · rintro ⟨index, ⟨hparity, htime⟩, _⟩
    have holdMem : toyAffineCrossingTime X V (toyPolygonPairFirst m index.1 index.2)
        (toyPolygonPairSecond m index.1 index.2) ∈ Set.Icc 0 (2 * tau) := by
      rw [toyPolygonPair_crossingTime_eq_group m hm tau htau index.1 index.2 hparity]
      exact Set.Ioo_subset_Icc_self (toy_polygon_group_time_mem_Ioo m hm tau htau index.1)
    have hnewMem := (hwindow u huWindow (toyPolygonPairFirst m index.1 index.2)
      (toyPolygonPairSecond m index.1 index.2) (toyPolygonPair_ne m index.1 index.2 hparity)).1.mpr
      holdMem
    have hmem : time ∈ Set.Icc 0 horizon := by
      change (time : ℝ) ∈ Set.Icc 0 (2 * tau)
      rw [htime]
      exact hnewMem
    exact ⟨hmem, ⟨index.2.castSucc, index.2.succ, -direction,
      hcollision u huCollision d direction hunit epsilon hepsilon index.1 index.2 hparity time htime⟩⟩

/-- The literal perturbed native pair-time map is an equivalence from the
parity-correct original indices to the original collision occurrences.
Its inverse comes from actual collision coverage and unique event times,
not from equality of carrier cardinalities. The displayed evaluation law
retains the original time of every original native pair. -/
theorem toy_polygon_collision_occurrence_equiv (m : ℕ) (hm : 2 ≤ m)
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
        ∃ eventMap :
          {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ≃
            CollisionOccurrenceOn epsilon
              (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
              horizon,
          ∀ index, ((eventMap index).1 : ℝ) =
            toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1.1 index.1.2)
              (toyPolygonPairSecond m index.1.1 index.1.2) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
  obtain ⟨occurrenceBound, hoccurrenceBound, hoccurrence⟩ :=
    toy_polygon_collision_occurrence_iff_existsUnique m hm tau htau
  obtain ⟨windowBound, hwindowBound, hwindow⟩ :=
    toy_polygon_quadratic_window_stability m hm tau htau
  obtain ⟨distinctBound, hdistinctBound, hdistinct⟩ :=
    toyPolygonPair_quadratic_native_times_distinct m hm tau htau
  refine ⟨min occurrenceBound (min windowBound distinctBound),
    lt_min hoccurrenceBound (lt_min hwindowBound hdistinctBound), ?_⟩
  intro u hu d direction hunit epsilon hepsilon
  let Y := fun label => X label + u * V label ^ 2
  let gamma := toySortedRodTrajectory direction epsilon Y V
  let nativeTime := fun index : Fin 4 × Fin (2 * m + 1) =>
    toyAffineCrossingTime Y V (toyPolygonPairFirst m index.1 index.2)
      (toyPolygonPairSecond m index.1 index.2)
  have huOccurrence : u ∈ Set.Ioc 0 occurrenceBound := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huWindow : u ∈ Set.Icc 0 windowBound :=
    ⟨hu.1.le, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have huDistinct : u ∈ Set.Ioc 0 distinctBound :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hnativeMem (index : Fin 4 × Fin (2 * m + 1))
      (hparity : index.2.val % 2 = index.1.val % 2) :
      nativeTime index ∈ Set.Icc 0 (2 * tau) := by
    apply (hwindow u huWindow (toyPolygonPairFirst m index.1 index.2)
      (toyPolygonPairSecond m index.1 index.2) (toyPolygonPair_ne m index.1 index.2 hparity)).1.mpr
    rw [toyPolygonPair_crossingTime_eq_group m hm tau htau index.1 index.2 hparity]
    exact Set.Ioo_subset_Icc_self (toy_polygon_group_time_mem_Ioo m hm tau htau index.1)
  let eventMap (index : {index : Fin 4 × Fin (2 * m + 1) //
      index.2.val % 2 = index.1.val % 2}) : CollisionOccurrenceOn epsilon gamma horizon :=
    ⟨⟨nativeTime index.1, (hnativeMem index.1 index.2).1⟩,
      (hoccurrence u huOccurrence d direction hunit epsilon hepsilon _).mpr
        ⟨index.1, ⟨index.2, rfl⟩, fun other hother => by
          by_contra hne
          exact hdistinct u huDistinct other.1 index.1.1 other.2 index.1.2
            hother.1 index.2 hne hother.2.symm⟩⟩
  have hinjective : Function.Injective eventMap := by
    intro first second heq
    apply Subtype.ext
    have htimes : nativeTime first.1 = nativeTime second.1 :=
      congrArg (fun event : CollisionOccurrenceOn epsilon gamma horizon => (event.1 : ℝ)) heq
    by_contra hne
    exact hdistinct u huDistinct first.1.1 second.1.1 first.1.2 second.1.2
      first.2 second.2 hne htimes
  have hsurjective : Function.Surjective eventMap := by
    intro event
    obtain ⟨index, ⟨hparity, htime⟩, _⟩ :=
      (hoccurrence u huOccurrence d direction hunit epsilon hepsilon event.1).mp event.2
    refine ⟨⟨index, hparity⟩, ?_⟩
    apply Subtype.ext
    apply NNReal.eq
    exact htime.symm
  exact ⟨Equiv.ofBijective eventMap ⟨hinjective, hsurjective⟩, fun _ => rfl⟩

end Boltzmann.Molecule
