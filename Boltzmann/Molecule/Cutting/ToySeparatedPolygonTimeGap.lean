module

public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonOccurrences

/-!
# Diameter-independent separation of the actual native event times

The original parity-correct polygon index and isolated-atom index retain
exactly their existing pair-time and early-time formulas. The actual event
bijection at diameter one half proves the time function injective, since an
original collision occurrence is a subtype of its nonnegative time. A finite
minimum then gives a positive gap for each fixed positive perturbation.

The perturbation bound is chosen after the size and layer width; the gap is
chosen after that perturbation and before any later diameter. No index is
chosen from a count and no collision-simplicity hypothesis is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem finite_injective_gap {Index : Type*} [Finite Index] [Nonempty Index]
    (clock : Index → ℝ) (hinj : Function.Injective clock) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ first second, first ≠ second →
      delta ≤ |clock first - clock second| := by
  classical
  let gap := fun pair : Index × Index =>
    if pair.1 = pair.2 then (1 : ℝ) else |clock pair.1 - clock pair.2|
  have hpos (pair : Index × Index) : 0 < gap pair := by
    dsimp only [gap]
    split_ifs with heq
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr (fun h => heq (hinj h)))
  obtain ⟨pair, hmin⟩ := Finite.exists_min gap
  refine ⟨gap pair, hpos pair, ?_⟩
  intro first second hne
  simpa only [gap, ite_eq_right hne] using hmin (first, second)

/-- The literal native clock is injective throughout one fixed positive
perturbation interval, proved using the actual collision occurrence map. -/
theorem toySeparatedPolygonTrajectory_native_time_injective
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    let clock := fun u (event :
        {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit) =>
      match event with
      | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
          (toyPolygonPairFirst m index.1.1 index.1.2)
          (toyPolygonPairSecond m index.1.1 index.1.2)
      | Sum.inr _ => tStar
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta, Function.Injective (clock u) := by
  obtain ⟨eta, heta, hmaps⟩ :=
    toySeparatedPolygonTrajectory_collision_occurrence_equiv m hm tau htau
  refine ⟨eta, heta, ?_⟩
  intro u hu
  obtain ⟨eventMap, hcore, htail⟩ := hmaps u hu (1 / 2) (by norm_num)
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let clock := fun (event :
      {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit) =>
    match event with
    | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
        (toyPolygonPairFirst m index.1.1 index.1.2)
        (toyPolygonPairSecond m index.1.1 index.1.2)
    | Sum.inr _ => tStar
  have hread (event) : ((eventMap event).val : ℝ) = clock event := by
    cases event with
    | inl index => exact hcore index
    | inr isolated => cases isolated; exact htail
  change Function.Injective clock
  intro first second heq
  apply eventMap.injective
  apply Subtype.ext
  apply NNReal.eq
  exact (hread first).trans (heq.trans (hread second).symm)

/-- For each fixed positive perturbation, all distinct original native
events have one positive time gap independent of every later diameter. -/
theorem toySeparatedPolygonTrajectory_native_time_gap
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    let clock := fun u (event :
        {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit) =>
      match event with
      | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
          (toyPolygonPairFirst m index.1.1 index.1.2)
          (toyPolygonPairSecond m index.1.1 index.1.2)
      | Sum.inr _ => tStar
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∃ delta : ℝ, 0 < delta ∧ ∀ first second, first ≠ second →
        delta ≤ |clock u first - clock u second| := by
  obtain ⟨eta, heta, hinj⟩ :=
    toySeparatedPolygonTrajectory_native_time_injective m hm tau htau
  refine ⟨eta, heta, ?_⟩
  intro u hu
  exact finite_injective_gap _ (hinj u hu)

end

end Boltzmann.Molecule
