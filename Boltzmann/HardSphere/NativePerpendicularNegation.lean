module

public import Boltzmann.HardSphere.SphereReflection
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Native perpendicular negation for the first collision coordinates



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1, printed pages
79--80, (9.30)--(9.33). The first output coordinates use the opposite
normal from the paper and a transverse velocity xi with theta = -xi.
The literal negation map between their intrinsic perpendicular spaces
preserves native Euclidean volume with coefficient one.

This is not ambient volume restricted to a hyperplane. The lower-integral
identity retains an arbitrary nonnegative test, including infinite values,
without a measurability or finite-mass premise. No collision-source law,
time-domain reversal, fixed-flag change or singular-fiber claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePerpendicularNegation

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem perpendicular_eq_neg {d : ℕ} (omega : CollisionNormal d) :
    (Submodule.span ℝ {(omega : Velocity d)})ᗮ =
      (Submodule.span ℝ {(collisionNormalNeg omega : Velocity d)})ᗮ := by
  ext u
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  change inner ℝ (omega : Velocity d) u = 0 ↔
    inner ℝ (-(omega : Velocity d)) u = 0
  rw [inner_neg_left, neg_eq_zero]

/-- The native perpendicular sign change is literal ambient negation,
with the target normal given by the existing collision-normal negation. -/
def perpendicularNegation {d : ℕ} (omega : CollisionNormal d) :
    (Submodule.span ℝ {(omega : Velocity d)})ᗮ ≃ₗᵢ[ℝ]
      (Submodule.span ℝ {(collisionNormalNeg omega : Velocity d)})ᗮ :=
  (LinearIsometryEquiv.neg ℝ :
    (Submodule.span ℝ {(omega : Velocity d)})ᗮ ≃ₗᵢ[ℝ]
      (Submodule.span ℝ {(omega : Velocity d)})ᗮ).trans
    (LinearIsometryEquiv.ofEq _ _ (perpendicular_eq_neg omega))

/-- No coordinate or Jacobian is hidden in the perpendicular isometry. -/
theorem perpendicularNegation_apply {d : ℕ} (omega : CollisionNormal d)
    (w : (Submodule.span ℝ {(omega : Velocity d)})ᗮ) :
    (perpendicularNegation omega w : Velocity d) = -(w : Velocity d) := rfl

/-- Native volume on the two intrinsic subspaces is preserved exactly,
including a zero-dimensional perpendicular fiber. -/
theorem measurePreserving_perpendicularNegation {d : ℕ} (omega : CollisionNormal d) :
    MeasurePreserving (perpendicularNegation omega)
      (volume : Measure (Submodule.span ℝ {(omega : Velocity d)})ᗮ)
      (volume : Measure
        (Submodule.span ℝ {(collisionNormalNeg omega : Velocity d)})ᗮ) :=
  (perpendicularNegation omega).measurePreserving

/-- The paper's theta = -xi substitution preserves the SAME nonnegative
test and native perpendicular volume, with no regularity hypothesis on H. -/
theorem lintegral_perpendicular_eq_neg {d : ℕ} (omega : CollisionNormal d)
    (H : Velocity d → ℝ≥0∞) :
    (∫⁻ w : (Submodule.span ℝ {(omega : Velocity d)})ᗮ,
      H (w : Velocity d)) =
      ∫⁻ theta : (Submodule.span ℝ {(collisionNormalNeg omega : Velocity d)})ᗮ,
        H (-(theta : Velocity d)) := by
  exact MeasurePreserving.lintegral_map_equiv
    (fun w : (Submodule.span ℝ {(omega : Velocity d)})ᗮ => H (w : Velocity d))
    (perpendicularNegation omega).symm.toMeasurableEquiv
    (perpendicularNegation omega).symm.measurePreserving

end

end Boltzmann.HardSphere.NativePerpendicularNegation
