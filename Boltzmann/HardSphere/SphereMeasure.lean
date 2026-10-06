module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Collision-normal surface measure

The paper integrates collision normals against the ordinary, unnormalized
surface measure `dω` on the Euclidean unit sphere.  Mathlib's
`Measure.toSphere` constructs exactly that measure from ambient Lebesgue
volume.  The declarations below fix this convention and record its polar
coordinate characterization and total mass.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open Set
open scoped Pointwise

noncomputable section

/-- The unit sphere of collision normals in velocity space. -/
abbrev CollisionNormal (d : ℕ) := Metric.sphere (0 : Boltzmann.Velocity d) 1

/-- The ordinary, unnormalized surface measure on collision normals, obtained
from ambient Lebesgue volume by the polar-coordinate construction. -/
def collisionSphereMeasure (d : ℕ) : Measure (CollisionNormal d) :=
  (volume : Measure (Boltzmann.Velocity d)).toSphere

/-- The collision sphere measure is finite: it is the dimension times the
ambient measure of the unit ball, which is finite in finite dimension.

This is what makes the sphere factor usable in Tonelli's theorem, which needs
the measure to be s-finite. -/
instance isFiniteMeasure_collisionSphereMeasure {d : ℕ} :
    IsFiniteMeasure (collisionSphereMeasure d) := by
  constructor
  rw [collisionSphereMeasure, Measure.toSphere_apply_univ]
  exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top

/-- A collision normal has Euclidean norm one. -/
@[simp]
theorem CollisionNormal.norm_coe {d : ℕ} (ω : CollisionNormal d) :
    ‖(ω : Boltzmann.Velocity d)‖ = 1 := by
  rw [← dist_zero_right]
  exact ω.property

/-- Polar-coordinate characterization of the collision-normal measure on
measurable subsets of the sphere. -/
theorem collisionSphereMeasure_apply {d : ℕ} {s : Set (CollisionNormal d)}
    (hs : MeasurableSet s) :
    collisionSphereMeasure d s =
      d * (volume : Measure (Boltzmann.Velocity d))
        (Set.Ioo (0 : ℝ) 1 •
          (fun ω : CollisionNormal d => (ω : Boltzmann.Velocity d)) '' s) := by
  unfold collisionSphereMeasure CollisionNormal
  rw [Measure.toSphere_apply' _ hs]
  rw [finrank_euclideanSpace_fin]

/-- The total collision-normal mass is the standard surface area: dimension
times the Lebesgue volume of the Euclidean unit ball. -/
@[simp]
theorem collisionSphereMeasure_univ (d : ℕ) :
    collisionSphereMeasure d Set.univ =
      d * (volume : Measure (Boltzmann.Velocity d)) (Metric.ball 0 1) := by
  unfold collisionSphereMeasure CollisionNormal
  rw [Measure.toSphere_apply_univ]
  rw [finrank_euclideanSpace_fin]

/-- In every positive dimension, the collision-normal surface measure is
nonzero. -/
theorem collisionSphereMeasure_ne_zero {d : ℕ} (hd : 0 < d) :
    collisionSphereMeasure d ≠ 0 := by
  let i : Fin d := ⟨0, hd⟩
  letI : Nonempty (Fin d) := ⟨i⟩
  unfold collisionSphereMeasure
  exact Measure.toSphere_ne_zero (volume : Measure (Boltzmann.Velocity d))

end

end Boltzmann.HardSphere
