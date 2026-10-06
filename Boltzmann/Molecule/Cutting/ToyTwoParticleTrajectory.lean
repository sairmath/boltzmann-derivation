module

public import Boltzmann.Molecule.Cutting.ToySortedCollision
public import Mathlib.Tactic.FinCases

/-!
# The isolated two-particle affine collision

The existing sorted-rod construction with two original labels is globally
admissible. The symmetric affine data collide at their specified time,
with the original physical ranks zero and one and the original normal.
This module does not append another trajectory or assert spatial separation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

private theorem toy_two_label_pair_unique (first second a b : Fin 2)
    (hne : first ≠ second) (hab : a ≠ b) :
    (a = first ∧ b = second) ∨ (a = second ∧ b = first) := by
  fin_cases first <;> fin_cases second <;> fin_cases a <;> fin_cases b <;> simp_all

/-- Every two-label sorted affine path with distinct original velocities
satisfies the original admissibility predicate on all nonnegative times. -/
theorem toy_sorted_two_particle_admissible {d : ℕ}
    (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (X V : Fin 2 → ℝ)
    (hV : Function.Injective V) :
    AdmissibleTrajectoryOn epsilon (toySortedRodTrajectory direction epsilon X V) Set.univ := by
  apply toySortedRodTrajectory_admissibleOn_of_simple direction hunit epsilon hepsilon X V hV
  intro _ _ first second hne _ a b hab _
  exact toy_two_label_pair_unique first second a b hne hab

/-- The symmetric original two-label data collide at the specified
nonnegative time, in physical rank order zero then one. -/
theorem toy_sorted_two_particle_collision {d : ℕ}
    (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (time : ℝ≥0) :
    let X : Fin 2 → ℝ := ![-(time : ℝ), (time : ℝ)]
    let V : Fin 2 → ℝ := ![1, -1]
    CollisionAtPair epsilon (toySortedRodTrajectory direction epsilon X V) time
      0 1 (-direction) := by
  let X : Fin 2 → ℝ := ![-(time : ℝ), (time : ℝ)]
  let V : Fin 2 → ℝ := ![1, -1]
  have hV : Function.Injective V := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [V] at hab
  have hposition : X 0 + (time : ℝ) * V 0 = X 1 + (time : ℝ) * V 1 := by
    simp [X, V]
  have hvelocity : V 1 < V 0 := by norm_num [V]
  have hunique : ∀ a b : Fin 2, a ≠ b →
      X a + (time : ℝ) * V a = X b + (time : ℝ) * V b →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    intro a b hab _
    exact toy_two_label_pair_unique 0 1 a b (by decide) hab
  have hcollision := toySortedRodTrajectory_collisionAtPair_of_simple direction hunit epsilon hepsilon
    X V hV time 0 1 hposition hvelocity hunique
  have horder := (toyGhostLabelPermutation_event_pair_adjacent X V (time : ℝ)
    0 1 hposition hvelocity hunique).1
  have hrankZero : (toyGhostLabelPermutation X V (time : ℝ)).symm 0 = 0 := by
    apply Fin.ext
    have hbound := ((toyGhostLabelPermutation X V (time : ℝ)).symm 1).isLt
    change ((toyGhostLabelPermutation X V (time : ℝ)).symm 0).val <
      ((toyGhostLabelPermutation X V (time : ℝ)).symm 1).val at horder
    change _ = 0
    omega
  have hrankOne : (toyGhostLabelPermutation X V (time : ℝ)).symm 1 = 1 := by
    apply Fin.ext
    have hbound := ((toyGhostLabelPermutation X V (time : ℝ)).symm 1).isLt
    rw [hrankZero] at horder
    change 0 < ((toyGhostLabelPermutation X V (time : ℝ)).symm 1).val at horder
    change _ = 1
    omega
  simpa only [hrankZero, hrankOne] using hcollision


/-- The specified event is the entire original velocity-discontinuity
set of the symmetric two-particle trajectory, with no additional times. -/
theorem toy_sorted_two_particle_discontinuityTimes {d : ℕ}
    (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (time : ℝ≥0) :
    let X : Fin 2 → ℝ := ![-(time : ℝ), (time : ℝ)]
    let V : Fin 2 → ℝ := ![1, -1]
    velocityDiscontinuityTimes (toySortedRodTrajectory direction epsilon X V) = {time} := by
  let X : Fin 2 → ℝ := ![-(time : ℝ), (time : ℝ)]
  let V : Fin 2 → ℝ := ![1, -1]
  have hV : Function.Injective V := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [V] at hab
  ext t
  constructor
  · intro ht
    have hcross := toySortedRodTrajectory_discontinuityTimes_subset direction epsilon X V hV ht
    obtain ⟨first, second, horder, heq⟩ :=
      (mem_toyAffineCrossingTimes_iff X V hV (t : ℝ)).mp hcross
    have hfirst : first = 0 := by
      apply Fin.ext
      have := second.isLt
      change first.val < second.val at horder
      change _ = 0
      omega
    have hsecond : second = 1 := by
      apply Fin.ext
      have := second.isLt
      rw [hfirst] at horder
      change 0 < second.val at horder
      change _ = 1
      omega
    rw [hfirst, hsecond] at heq
    simp only [X, V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_neg] at heq
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    change (t : ℝ) = time
    linarith
  · intro ht
    have heq : t = time := Set.mem_singleton_iff.mp ht
    subst t
    exact ⟨0, (toy_sorted_two_particle_collision direction hunit epsilon hepsilon time).discontinuities.first⟩

end Boltzmann.Molecule
