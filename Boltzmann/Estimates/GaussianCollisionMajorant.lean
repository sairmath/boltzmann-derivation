module

public import Boltzmann.Estimates.GaussianCollisionMoment

/-!
# A finite measurable Gaussian collision majorant

Source: complete Definition 1.4 and Theorem 1, printed pages 5--7, and
Proposition A.1 with its complete proof, pages 188--189 of the locked paper.

This explicit nonnegative function retains the actual positive-part
collision kernel, partner-velocity Gaussian, and ordinary unnormalized
full-sphere surface measure. Its finiteness follows from the proved Gaussian
collision moment for positive weight. Its velocity measurability follows
from genuine joint measurability and two parameter integrals, even without
positive weight. No integral finiteness or measurability is assumed.

The function is an analytic majorant intended for separate gain/loss
comparison theorems. This file makes no density bound, pointwise solution,
time-integrability, or time-dependent conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The explicit Gaussian collision majorant, with the literal outer
partner-velocity and inner full-sphere integration convention. -/
def gaussianCollisionMajorant (A b : ℝ) (v : Boltzmann.Velocity d) : ℝ≥0∞ :=
  (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
    ∫⁻ v₁ : Boltzmann.Velocity d,
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))
        ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume

/-- Positive Gaussian weight makes this actual majorant finite at every
velocity in every finite dimension. -/
theorem gaussianCollisionMajorant_ne_top (A : ℝ) {b : ℝ} (hb : 0 < b)
    (v : Boltzmann.Velocity d) : gaussianCollisionMajorant A b v ≠ ⊤ :=
  ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top)
    (lintegral_collisionKernel_mul_gaussian_ne_top hb v)

/-- Jointly measurable parameter integration gives velocity measurability
with no assumed finiteness and no positivity restriction on the weight. -/
theorem measurable_gaussianCollisionMajorant (A b : ℝ) :
    Measurable (gaussianCollisionMajorant (d := d) A b) := by
  have joint : Measurable
      (fun p : (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
          Boltzmann.HardSphere.CollisionNormal d ↦
        collisionKernelENNReal p.1.1 p.1.2 p.2 *
          ENNReal.ofReal (Real.exp (-b * ‖p.1.2‖ ^ 2))) :=
    measurable_collisionKernelENNReal.mul (by fun_prop)
  have sphere : Measurable (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d ↦
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        collisionKernelENNReal p.1 p.2 ω * ENNReal.ofReal (Real.exp (-b * ‖p.2‖ ^ 2))
        ∂Boltzmann.HardSphere.collisionSphereMeasure d) :=
    joint.lintegral_prod_right'
  have velocity : Measurable (fun v : Boltzmann.Velocity d ↦
      ∫⁻ v₁ : Boltzmann.Velocity d,
        ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
          collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))
          ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume) :=
    sphere.lintegral_prod_right'
  exact (show Measurable (fun v : Boltzmann.Velocity d ↦
    ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) by
      fun_prop).mul velocity

end Boltzmann.Kinetic

end
