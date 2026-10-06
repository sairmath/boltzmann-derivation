module

public import Boltzmann.Molecule.Cutting.ToyPolygonPerturbedEvents
public import Boltzmann.Molecule.Cutting.ToySortedCollision

/-!
# Admissibility of the actual perturbed polygon sorted trajectory

The small perturbation is chosen from the original polygon labels and time
scale before the dimension, unit direction, and positive particle diameter.
The proved original-pair event uniqueness supplies the simplicity needed by
the existing concrete sorted-trajectory collision and admissibility theorem.
There is no assumed trajectory, collision, or simplicity certificate.

The conclusion is the original localized admissibility predicate on the
closed two-layer time window. It does not identify an associated molecule,
assert a kernel value or support mass, or claim any input-density property.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- A common positive perturbation bound, independent of particle diameter
and embedding direction, gives an actual admissible sorted trajectory on
the entire original two-layer window for every positive parameter below
that bound. -/
theorem toy_polygon_sorted_admissible_on (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (d : ℕ) (direction : Velocity d) (epsilon : ℝ), ‖direction‖ = 1 → 0 < epsilon →
        AdmissibleTrajectoryOn epsilon
          (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
          {time : ℝ≥0 | (time : ℝ) ∈ Set.Icc 0 (2 * tau)} := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  change ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
    ∀ (d : ℕ) (direction : Velocity d) (epsilon : ℝ), ‖direction‖ = 1 → 0 < epsilon →
      AdmissibleTrajectoryOn epsilon
        (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
        {time : ℝ≥0 | (time : ℝ) ∈ Set.Icc 0 (2 * tau)}
  obtain ⟨eta, heta, hsimple⟩ := toy_polygon_quadratic_pair_events_simple m hm tau htau
  refine ⟨eta, heta, ?_⟩
  intro u hu d direction epsilon hunit hepsilon
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩
      (by omega) tau htau
    push_cast at h
    exact h
  apply toySortedRodTrajectory_admissibleOn_of_simple direction hunit epsilon hepsilon
    (fun label => X label + u * V label ^ 2) V hV
  intro time htime first second hne hposition third fourth hneNext hpositionNext
  have hvelocity : V first ≠ V second := fun heq => hne (hV heq)
  have hvelocityNext : V third ≠ V fourth := fun heq => hneNext (hV heq)
  have hfirstTime :
      toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second =
        (time : ℝ) :=
    ((toyAffineCrossingTime_eq_iff _ V first second hvelocity (time : ℝ)).mpr hposition).symm
  have hnextTime :
      toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V third fourth =
        (time : ℝ) :=
    ((toyAffineCrossingTime_eq_iff _ V third fourth hvelocityNext (time : ℝ)).mpr hpositionNext).symm
  apply hsimple u hu first second third fourth hne hneNext
  · change toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second ∈
      Set.Icc 0 (2 * tau)
    rw [hfirstTime]
    exact htime
  · exact hfirstTime.trans hnextTime.symm

end Boltzmann.Molecule
