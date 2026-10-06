module

public import Boltzmann.Estimates.CollisionIncrementGaussianIntegral
public import Boltzmann.Estimates.GaussianCollisionMajorant

/-!
# A uniform Gaussian reserve bound for the actual gain majorant

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. A positive loss of velocity weight absorbs the actual collision
kernel. The existing full-energy Gaussian estimate is integrated against
the actual partner Gaussian and unnormalized full collision sphere.

The resulting finite coefficient is uniform in incoming velocity. This
is an analytic bound for the actual majorant, not an assumed source
pointwise Gaussian bound, density evolution estimate, finite ordinary
Bol norm, or replacement of a spatial essential supremum by a supremum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Boltzmann.Estimates Boltzmann.HardSphere
open scoped ENNReal

noncomputable section

/-- The genuine full-sphere gain coefficient after spending a positive
velocity-weight reserve from b to beta. -/
def gaussianGainReserveCoefficient (A beta b : ℝ) (d : ℕ) : ℝ≥0∞ :=
  collisionLocalizationMass beta d *
    ENNReal.ofReal (2 / Real.sqrt (b - beta)) * ENNReal.ofReal A ^ 2

/-- Positive remaining partner weight makes the actual reserve
coefficient finite; no density or norm premise is needed. -/
theorem gaussianGainReserveCoefficient_ne_top
    {d : ℕ} {beta : ℝ} (hbeta : 0 < beta) (A b : ℝ) :
    gaussianGainReserveCoefficient A beta b d ≠ ⊤ :=
  ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (collisionLocalizationMass_ne_top hbeta)
      ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- A strictly positive velocity-weight reserve gives a uniform weighted
bound on the existing Gaussian gain majorant, with its exact A squared
amplitude, actual positive-part kernel and original sphere measure. -/
theorem maxwellianWeight_mul_gaussianCollisionMajorant_le
    {d : ℕ} {beta b A : ℝ} (hgap : beta < b)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    maxwellianWeight beta (x, v) * gaussianCollisionMajorant A b v ≤
      gaussianGainReserveCoefficient A beta b d := by
  let w : ℝ≥0∞ := maxwellianWeight beta (x, v) *
    (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)))
  have hw : w ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
  have heq (u : Boltzmann.Velocity d) (ω : CollisionNormal d) :
      w * (collisionKernelENNReal v u ω *
        ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2))) =
      (ENNReal.ofReal (Real.exp (-beta * ‖u‖ ^ 2)) *
        ENNReal.ofReal (collisionKernel v u ω *
          Real.exp ((beta - b) * (‖v‖ ^ 2 + ‖u‖ ^ 2)))) *
        ENNReal.ofReal A ^ 2 := by
    dsimp only [w, maxwellianWeight, collisionKernelENNReal]
    rw [ENNReal.ofReal_mul (collisionKernel_nonneg _ _ _)]
    have hexp :
        ENNReal.ofReal (Real.exp (beta * ‖v‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)) =
        ENNReal.ofReal (Real.exp (-beta * ‖u‖ ^ 2)) *
          ENNReal.ofReal (Real.exp ((beta - b) * (‖v‖ ^ 2 + ‖u‖ ^ 2))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    calc
      _ = ((ENNReal.ofReal (Real.exp (beta * ‖v‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
          ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2))) *
          ENNReal.ofReal (collisionKernel v u ω) * ENNReal.ofReal A ^ 2 := by ring
      _ = _ := by rw [hexp]; ring
  calc
    _ = ∫⁻ u : Boltzmann.Velocity d, ∫⁻ ω : CollisionNormal d,
        w * (collisionKernelENNReal v u ω *
          ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)))
        ∂collisionSphereMeasure d ∂volume := by
      simp_rw [lintegral_const_mul' w _ hw]
      exact (mul_assoc _ _ _).symm
    _ = ∫⁻ u : Boltzmann.Velocity d, ∫⁻ ω : CollisionNormal d,
        (ENNReal.ofReal (Real.exp (-beta * ‖u‖ ^ 2)) *
          ENNReal.ofReal (collisionKernel v u ω *
            Real.exp ((beta - b) * (‖v‖ ^ 2 + ‖u‖ ^ 2)))) *
          ENNReal.ofReal A ^ 2
        ∂collisionSphereMeasure d ∂volume := by
      apply lintegral_congr
      intro u
      exact lintegral_congr (heq u)
    _ ≤ _ := by
      simpa only [mul_one, gaussianGainReserveCoefficient] using
        lintegral_partnerSphere_gaussian_weightDifference_mul_le
          beta (sub_pos.mpr hgap) (by norm_num : (0 : ℝ) < 1)
          (by linarith : beta - b ≤ -((b - beta) * 1)) v (ENNReal.ofReal A ^ 2)

/-- The finite uniform weighted bound is an actual Gaussian cap on the
gain majorant at every incoming velocity. Finiteness is established before
using the extended-to-real inverse. -/
theorem gaussianCollisionMajorant_le_gaussian_of_positive_reserve
    {d : ℕ} {beta b A : ℝ} (hbeta : 0 < beta) (hgap : beta < b)
    (v : Boltzmann.Velocity d) :
    gaussianCollisionMajorant A b v ≤
      ENNReal.ofReal (gaussianGainReserveCoefficient A beta b d).toReal *
        ENNReal.ofReal (Real.exp (-beta * ‖v‖ ^ 2)) := by
  apply le_gaussian_of_maxwellian (z := (0, v))
    (f := fun z : Boltzmann.PhasePoint d ↦ gaussianCollisionMajorant A b z.2)
  rw [ENNReal.ofReal_toReal (gaussianGainReserveCoefficient_ne_top hbeta A b)]
  exact maxwellianWeight_mul_gaussianCollisionMajorant_le hgap 0 v

end

end Boltzmann.Kinetic
