module

public import Boltzmann.HardSphere.NativePerpendicularSphereProfile
public import Boltzmann.HardSphere.ActualOutputNormal
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local smoothness of the actual native frame on an opposite hemisphere


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the frame prerequisite for the final change of variables
in (9.45). The existing total normal reflection is used unchanged.
For a nonzero displacement in the closed hemisphere opposite the fixed
reference normal, its actual squared difference denominator is at least
two. The total output normal agrees locally with its normalized-vector
formula, so ordinary calculus of the actual rational reflection proves
local smoothness without assuming a smooth global frame.

The final specialization is the ambient realization of the existing
native perpendicular-sphere transport. Its measure-preservation is
already proved separately and is not replaced by a new measure premise.
Dimension two retains its native perpendicular sphere. No derivative
bound, Jacobian estimate, source law, support implication, physical
boundary trace or unrestricted Delta conclusion is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeHemisphereFrameSmooth

open Filter MeasurableNormalReflection ActualOutputNormal NativePerpendicularSphereProfile
open scoped Topology

noncomputable section

/-- The actual reflection denominator stays uniformly away from zero on
the closed hemisphere opposite its fixed reference normal. -/
theorem normalReflection_denominator_ge_two
    {d : ℕ} (nref : CollisionNormal d) {X : Velocity d}
    (hX : X ≠ 0) (hhem : inner ℝ (nref : Velocity d) X ≤ 0) :
    (2 : ℝ) ≤ ‖(nref : Velocity d) -
      (outputNormal nref 0 X : Velocity d)‖ ^ 2 := by
  have direction : (outputNormal nref 0 X : Velocity d) = ‖X‖⁻¹ • X := by
    simpa only [sub_zero] using outputNormal_coe_of_ne nref 0 X hX
  have innerNonpositive :
      inner ℝ (nref : Velocity d) (outputNormal nref 0 X : Velocity d) ≤ 0 := by
    rw [direction, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg X)) hhem
  rw [norm_sub_sq_real, CollisionNormal.norm_coe, CollisionNormal.norm_coe]
  nlinarith

/-- The actual total reflection applied to any fixed ambient vector is
locally smooth at every nonzero displacement in the opposite hemisphere.
Only the local formula is used; no global smoothness is claimed. -/
theorem contDiffAt_normalReflection_outputNormal
    {d : ℕ} (nref : CollisionNormal d) (u : Velocity d) {X : Velocity d}
    (hX : X ≠ 0) (hhem : inner ℝ (nref : Velocity d) X ≤ 0) :
    ContDiffAt ℝ ⊤
      (fun Y : Velocity d => normalReflection nref (outputNormal nref 0 Y) u) X := by
  let normalized : Velocity d → Velocity d := fun Y => ‖Y‖⁻¹ • Y
  let difference : Velocity d → Velocity d := fun Y => (nref : Velocity d) - normalized Y
  have smoothNorm : ContDiffAt ℝ ⊤ (fun Y : Velocity d => ‖Y‖) X :=
    contDiffAt_norm ℝ hX
  have smoothNormalized : ContDiffAt ℝ ⊤ normalized X :=
    (smoothNorm.inv (norm_ne_zero_iff.mpr hX)).smul contDiffAt_id
  have smoothDifference : ContDiffAt ℝ ⊤ difference X :=
    contDiffAt_const.sub smoothNormalized
  have direction : (outputNormal nref 0 X : Velocity d) = normalized X := by
    simpa only [normalized, sub_zero] using outputNormal_coe_of_ne nref 0 X hX
  have denominatorBound : (2 : ℝ) ≤ ‖difference X‖ ^ 2 := by
    simpa only [difference, direction] using
      normalReflection_denominator_ge_two nref hX hhem
  have denominatorNonzero : ‖difference X‖ ^ 2 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) denominatorBound)
  have smoothDenominator : ContDiffAt ℝ ⊤
      (fun Y : Velocity d => ‖difference Y‖ ^ 2) X :=
    smoothDifference.norm_sq ℝ
  have smoothNumerator : ContDiffAt ℝ ⊤
      (fun Y : Velocity d => inner ℝ (difference Y) u) X :=
    smoothDifference.inner ℝ contDiffAt_const
  have smoothCoefficient : ContDiffAt ℝ ⊤
      (fun Y : Velocity d => (2 : ℝ) *
        (inner ℝ (difference Y) u / ‖difference Y‖ ^ 2)) X :=
    contDiffAt_const.mul (smoothNumerator.div smoothDenominator denominatorNonzero)
  have smoothFormula : ContDiffAt ℝ ⊤
      (fun Y : Velocity d => u - ((2 : ℝ) *
        (inner ℝ (difference Y) u / ‖difference Y‖ ^ 2)) • difference Y) X :=
    contDiffAt_const.sub (smoothCoefficient.smul smoothDifference)
  apply smoothFormula.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hX] with Y hY
  simpa only [difference, normalized, outputNormal_coe_of_ne nref 0 Y hY, sub_zero] using
    normalReflection_apply nref (outputNormal nref 0 Y) u

/-- The SAME local smoothness holds for the ambient unit vector delivered
by the actual native perpendicular-sphere equivalence. The reference
sphere vector remains fixed; no varying-sphere derivative is assumed. -/
theorem contDiffAt_perpendicularSphereReflection_outputNormal
    {d : ℕ} (nref : CollisionNormal d)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) 1)
    {X : Velocity d} (hX : X ≠ 0)
    (hhem : inner ℝ (nref : Velocity d) X ≤ 0) :
    ContDiffAt ℝ ⊤ (fun Y : Velocity d =>
      ((perpendicularSphereReflection nref (outputNormal nref 0 Y) theta :
        (Submodule.span ℝ {(outputNormal nref 0 Y : Velocity d)})ᗮ) : Velocity d)) X := by
  change ContDiffAt ℝ ⊤ (fun Y : Velocity d =>
    normalReflection nref (outputNormal nref 0 Y)
      ((theta : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) : Velocity d)) X
  exact contDiffAt_normalReflection_outputNormal nref _ hX hhem

end

end Boltzmann.HardSphere.NativeHemisphereFrameSmooth
