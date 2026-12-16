module

public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Kinetic.CollisionOperator

/-!
# Exact Gaussian weight factorization of the actual collision integrands

Source: complete locked-paper pages 188--189, especially (A.7), and the
collision rule (1.14), pages 6--7. The actual positive-kernel gain and loss
integrands factor into the partner Gaussian, the weight-difference energy
Gaussian, and the two weighted densities at the same spatial point.

The gain identity uses the proved conservation of collision energy; the
loss identity uses the unchanged incoming velocities. These are separate
pointwise identities, not termwise facts inferred from an integral identity.
Every equality is in ENNReal and remains valid for infinite densities.
No division by a density, real totalization, measurability, regularity,
Gaussian bound, time integrability, or propagation premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem maxwellianWeight_pair_factorization
    (betaTime betaEarlier : ℝ) (x : Boltzmann.Position d)
    (v v₁ u u₁ : Boltzmann.Velocity d)
    (henergy : ‖u‖ ^ 2 + ‖u₁‖ ^ 2 = ‖v‖ ^ 2 + ‖v₁‖ ^ 2) :
    maxwellianWeight betaTime (x, v) =
      ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) *
          (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
          (maxwellianWeight betaEarlier (x, u) *
            maxwellianWeight betaEarlier (x, u₁))) := by
  have hexp : Real.exp (betaTime * ‖v‖ ^ 2) =
      Real.exp (-betaTime * ‖v₁‖ ^ 2) *
        (Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) *
          (Real.exp (betaEarlier * ‖u‖ ^ 2) *
            Real.exp (betaEarlier * ‖u₁‖ ^ 2))) := by
    simp only [← Real.exp_add]
    congr 1
    nlinarith [congrArg (fun q : ℝ ↦ betaEarlier * q) henergy]
  simpa only [maxwellianWeight, ENNReal.ofReal_mul (Real.exp_nonneg _)] using
    congrArg ENNReal.ofReal hexp

/-- Literal weighted gain factorization (A.7), retaining the two actual
post-collision velocities and the same positive kernel and spatial point. -/
theorem maxwellianWeight_mul_collisionGainIntegrand_eq
    (betaTime betaEarlier : ℝ) (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    maxwellianWeight betaTime (x, v) * collisionGainIntegrand f x v v₁ ω =
      ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) *
          (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
          (collisionKernelENNReal v v₁ ω *
            (bolIntegrand betaEarlier f
                (x, Boltzmann.HardSphere.postVelocity v v₁ ω) *
              bolIntegrand betaEarlier f
                (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)))) := by
  rw [maxwellianWeight_pair_factorization betaTime betaEarlier x v v₁
    (Boltzmann.HardSphere.postVelocity v v₁ ω)
    (Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)
    (Boltzmann.HardSphere.postCollision_energy v v₁ ω
      (Boltzmann.HardSphere.CollisionNormal.norm_coe ω))]
  simp only [collisionGainIntegrand, bolIntegrand]
  ring

/-- Literal weighted loss factorization (A.7), with the two original
incoming velocities. No cancellation or gain-term equality is assumed. -/
theorem maxwellianWeight_mul_collisionLossIntegrand_eq
    (betaTime betaEarlier : ℝ) (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    maxwellianWeight betaTime (x, v) * collisionLossIntegrand f x v v₁ ω =
      ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) *
          (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
          (collisionKernelENNReal v v₁ ω *
            (bolIntegrand betaEarlier f (x, v) *
              bolIntegrand betaEarlier f (x, v₁)))) := by
  rw [maxwellianWeight_pair_factorization betaTime betaEarlier x v v₁ v v₁ rfl]
  simp only [collisionLossIntegrand, bolIntegrand]
  ring

end

end Boltzmann.Kinetic
