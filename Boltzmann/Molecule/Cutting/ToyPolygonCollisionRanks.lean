module

public import Boltzmann.Molecule.Cutting.ToyPolygonPerturbedEvents
public import Boltzmann.Molecule.Cutting.ToyPolygonPerturbationWindow
public import Boltzmann.Molecule.Cutting.ToyPolygonPerturbationRanks
public import Boltzmann.Molecule.Cutting.ToySortedCollision

/-!
# Actual collisions at the original native polygon ranks

The original native pair occupies its two original adjacent ranks at its
own perturbed crossing time. Complete original-pair window simplicity
supplies the precise scalar event hypothesis of the existing collision
law. The perturbation bound is chosen before the ambient direction and
sphere diameter. No collision or rank identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- Every native pair is an actual collision of its original adjacent
physical ranks, with the original oriented normal, throughout one common
positive perturbation interval independent of the sphere diameter. -/
theorem toy_polygon_quadratic_collision_at_native_ranks (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (d : ℕ) (direction : Velocity d), ‖direction‖ = 1 →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∀ (group : Fin 4) (atom : Fin (2 * m + 1)), atom.val % 2 = group.val % 2 →
      ∀ time : ℝ≥0,
      (time : ℝ) = toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
        (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom) →
      CollisionAtPair epsilon
        (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
        time atom.castSucc atom.succ (-direction) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  obtain ⟨rankBound, hrankBound, hrank⟩ := toyGhostLabelPermutation_polygon_pairs_small m hm tau htau
  obtain ⟨windowBound, hwindowBound, hwindow⟩ := toy_polygon_quadratic_window_stability m hm tau htau
  obtain ⟨simpleBound, hsimpleBound, hsimple⟩ := toy_polygon_quadratic_pair_events_simple m hm tau htau
  refine ⟨min rankBound (min windowBound simpleBound),
    lt_min hrankBound (lt_min hwindowBound hsimpleBound), ?_⟩
  intro u hu d direction hunit epsilon hepsilon group atom hparity time htime
  let Y := fun label => X label + u * V label ^ 2
  let first := toyPolygonPairFirst m group atom
  let second := toyPolygonPairSecond m group atom
  have hurank : u ∈ Set.Icc 0 rankBound := ⟨hu.1.le, hu.2.trans (min_le_left _ _)⟩
  have huwindow : u ∈ Set.Icc 0 windowBound :=
    ⟨hu.1.le, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have husimple : u ∈ Set.Ioc 0 simpleBound :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩ (by omega) tau htau
    push_cast at h
    exact h
  have hne : first ≠ second := toyPolygonPair_ne m group atom hparity
  have hvelocity : V second < V first :=
    sub_pos.mp (toyPolygonPair_velocity_difference m hm group atom hparity tau htau).2
  have hposition : Y first + (time : ℝ) * V first = Y second + (time : ℝ) * V second :=
    (toyAffineCrossingTime_eq_iff Y V first second (ne_of_gt hvelocity) _).mp htime
  have holdMem : toyAffineCrossingTime X V first second ∈ Set.Icc 0 (2 * tau) := by
    rw [toyPolygonPair_crossingTime_eq_group m hm tau htau group atom hparity]
    exact Set.Ioo_subset_Icc_self (toy_polygon_group_time_mem_Ioo m hm tau htau group)
  have hmem : toyAffineCrossingTime Y V first second ∈ Set.Icc 0 (2 * tau) :=
    ((hwindow u huwindow first second hne).1).mpr holdMem
  have hunique : ∀ a b, a ≠ b →
      Y a + (time : ℝ) * V a = Y b + (time : ℝ) * V b →
      (a = first ∧ b = second) ∨ (a = second ∧ b = first) := by
    intro a b hab hcross
    have habVelocity : V a ≠ V b := fun h => hab (hV h)
    have habTime := (toyAffineCrossingTime_eq_iff Y V a b habVelocity (time : ℝ)).mpr hcross
    exact hsimple u husimple first second a b hne hab hmem (htime.symm.trans habTime)
  have hcollision := toySortedRodTrajectory_collisionAtPair_of_simple direction hunit epsilon hepsilon
    Y V hV time first second hposition hvelocity hunique
  have hpairs := hrank u hurank group atom hparity
  change toyGhostLabelPermutation Y V (toyAffineCrossingTime Y V first second) atom.castSucc = first ∧
    toyGhostLabelPermutation Y V (toyAffineCrossingTime Y V first second) atom.succ = second at hpairs
  rw [← htime] at hpairs
  dsimp only at hcollision
  rw [← hpairs.1, ← hpairs.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hcollision
  exact hcollision

end Boltzmann.Molecule
