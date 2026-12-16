module

public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonTrajectory

/-!
# A fixed actual velocity set for the separated polygon path

All velocity readers take values among the original polygon ghost velocities
along the first coordinate axis, together with the two original tail
velocities. This finite set depends only on the polygon size and layer width,
not on the quadratic perturbation, diameter, nonnegative time or particle.
The native append embeddings and original translated tail reader are used
literally; no admissibility or reduction certificate is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The actual core ghost velocities and the two actual tail velocities. -/
def toySeparatedPolygonVelocitySet (m : ℕ) (tau : ℝ) : Set (Velocity 3) :=
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let direction : Velocity 3 := EuclideanSpace.single (0 : Fin 3) 1
  Set.range (fun label => ((c / tau) * Real.sin (angle label)) • direction) ∪
    {direction, -direction}

/-- One fixed finite set contains every actual velocity reader, for all
perturbations, diameters, original times and original native particles. -/
theorem toySeparatedPolygonTrajectory_velocity_range (m : ℕ) (tau : ℝ) :
    (toySeparatedPolygonVelocitySet m tau).Finite ∧
      ∀ (u epsilon : ℝ) (time : ℝ≥0) (particle : Fin ((2 * m + 2) + 2)),
        trajectoryVelocity (toySeparatedPolygonTrajectory m tau u epsilon) particle time ∈
          toySeparatedPolygonVelocitySet m tau := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let direction : Velocity 3 := EuclideanSpace.single (0 : Fin 3) 1
  let shift : Position 3 := (2 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1
  change (Set.range (fun label => V label • direction) ∪ {direction, -direction}).Finite ∧ _
  refine ⟨(Set.finite_range _).union (Set.toFinite _), ?_⟩
  intro u epsilon time particle
  change trajectoryVelocity
    (toyAppendTrajectory
      (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
      (toyTrajectoryTranslate shift
        (toySortedRodTrajectory direction epsilon ![-tStar, tStar] ![1, -1])))
    particle time ∈ Set.range (fun label => V label • direction) ∪ {direction, -direction}
  refine Fin.addCases (fun core => ?_) (fun tail => ?_) particle
  · rw [toyAppendTrajectory_velocity_castAdd]
    apply Or.inl
    exact ⟨toyGhostLabelPermutation (fun label => X label + u * V label ^ 2) V
      (time : ℝ) core, rfl⟩
  · rw [toyAppendTrajectory_velocity_natAdd, toyTrajectoryTranslate_velocity]
    apply Or.inr
    change (![1, -1] (toyGhostLabelPermutation ![-tStar, tStar] ![1, -1]
      (time : ℝ) tail)) • direction ∈ {direction, -direction}
    generalize toyGhostLabelPermutation ![-tStar, tStar] ![1, -1] (time : ℝ) tail = label
    fin_cases label <;> simp

end

end Boltzmann.Molecule
