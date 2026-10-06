module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

/-!
# Determinant of the collision-time correction

An actual fixed-time billiard branch has a collision-time correction in
its derivative. The determinant of the fixed-normal velocity reflection
alone is therefore not the Jacobian of that branch. This module proves
the finite-dimensional rank-one determinant identity needed to account for
the time correction. Identification with the derivative of the explicit
one-collision branch is a separate obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Matrix
open scoped BigOperators

/-- Determinant of an identity map plus an actual rank-one update. -/
theorem det_id_add_smulRight {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ) (u : E) :
    LinearMap.det (LinearMap.id + f.smulRight u) = 1 + f u := by
  classical
  let b := Module.finBasis ℝ E
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_smulRight, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  have hsum : f u = ∑ i, (b.repr u i) * f (b i) := by
    nth_rw 1 [← b.sum_repr u]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hsum]
  simp only [dotProduct, Function.comp_apply, mul_comm]

/-- Factoring the actual rank-one correction through the base map gives
the determinant lemma without assuming that the base map is invertible. -/
theorem det_add_smulRight_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (f : E →ₗ[ℝ] ℝ) (u : E) :
    LinearMap.det (A + f.smulRight (A u)) = LinearMap.det A * (1 + f u) := by
  have he : A + f.smulRight (A u) = A.comp (LinearMap.id + f.smulRight u) := by
    ext x
    simp
  rw [he, LinearMap.det_comp, det_id_add_smulRight]

/-- The collision-time correction reverses the determinant sign of the
collision derivative when its normalized normal contraction is `-2`.
The incoming and outgoing vector fields remain explicit. -/
theorem det_collisionTimeCorrection {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗ[ℝ] E) (f : E →ₗ[ℝ] ℝ)
    (incoming outgoing : E)
    (hdet : LinearMap.det A.toLinearMap = -1)
    (hcontraction : f (A.symm outgoing - incoming) = -2) :
    LinearMap.det (A.toLinearMap + f.smulRight (outgoing - A incoming)) = 1 := by
  have he : outgoing - A incoming = A (A.symm outgoing - incoming) := by simp
  rw [he]
  change LinearMap.det (A.toLinearMap +
    f.smulRight (A.toLinearMap (A.symm outgoing - incoming))) = 1
  rw [det_add_smulRight_image, hdet, hcontraction]
  norm_num

end Boltzmann.HardSphere
