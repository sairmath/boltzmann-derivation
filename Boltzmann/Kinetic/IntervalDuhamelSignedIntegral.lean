module

public import Boltzmann.Kinetic.IntervalDuhamel
public import Boltzmann.Kinetic.CollisionRealIntegral

/-!
# The finite interval solution satisfies the literal signed Duhamel formula

Source: equations (1.13)--(1.14), printed pages 5--7, and the complete
Proposition A.1 proof, pages 188--189, especially (A.6).

The measurable finite time slices and collision finiteness come from the
existing finite classical interface. The proved real collision-integral
bridge and interval FTC are composed without changing their hypotheses.
Only time integrability remains explicit; no joint time-space measurability,
outside-time finiteness, solution existence or Maxwellian estimate is inferred.
The inner integral uses the unchanged full-sphere measure and positive kernel,
followed by the velocity integral and then the elapsed-time integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory intervalIntegral
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

/-- The interval collision integrand is the literal signed real collision
integral at the backward position, for every admitted time. -/
theorem FiniteIntervalClassicalBoltzmannSolution.intervalDuhamelIntegrand_eq_signedIntegral
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (t : ℝ) (z : Boltzmann.PhasePoint d)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
    intervalDuhamelIntegrand T f solution.equation.collision_finite t z s =
      ∫ v₁ : Boltzmann.Velocity d,
        ∫ ω : Boltzmann.HardSphere.CollisionNormal d,
          collisionKernel z.2 v₁ ω *
            ((f s (z.1 - (t - s) • z.2,
                Boltzmann.HardSphere.postVelocity z.2 v₁
                  (ω : Boltzmann.Velocity d))).toReal *
              (f s (z.1 - (t - s) • z.2,
                Boltzmann.HardSphere.postPartnerVelocity z.2 v₁
                  (ω : Boltzmann.Velocity d))).toReal -
              (f s (z.1 - (t - s) • z.2, z.2)).toReal *
                (f s (z.1 - (t - s) • z.2, v₁)).toReal)
          ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
  rw [intervalDuhamelIntegrand,
    intervalCollisionOperator_of_mem T f solution.equation.collision_finite s hs,
    collisionOperator_eq_iteratedIntegral (solution.measurable_on_interval s hs)]
  have time_eq : s - t = -(t - s) := by ring
  simp only [freeTransport, time_eq, neg_smul, sub_eq_add_neg]

/-- Equation (A.6) with the original signed real collision integrals, now
proved for the finite interval-classical representative. The displayed time
integrability premise is inherited from FTC, not silently derived from an
essential phase-space bound. -/
theorem FiniteIntervalClassicalBoltzmannSolution.duhamel_signedIntegral
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d)
    (integrable : IntervalIntegrable
      (intervalDuhamelIntegrand T f solution.equation.collision_finite t z) volume 0 t) :
    (f t z).toReal = (initial (z.1 - t • z.2, z.2)).toReal +
      ∫ s in (0 : ℝ)..t, ∫ v₁ : Boltzmann.Velocity d,
        ∫ ω : Boltzmann.HardSphere.CollisionNormal d,
          collisionKernel z.2 v₁ ω *
            ((f s (z.1 - (t - s) • z.2,
                Boltzmann.HardSphere.postVelocity z.2 v₁
                  (ω : Boltzmann.Velocity d))).toReal *
              (f s (z.1 - (t - s) • z.2,
                Boltzmann.HardSphere.postPartnerVelocity z.2 v₁
                  (ω : Boltzmann.Velocity d))).toReal -
              (f s (z.1 - (t - s) • z.2, z.2)).toReal *
                (f s (z.1 - (t - s) • z.2, v₁)).toReal)
          ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
  have identity := solution.equation.duhamel_of_intervalIntegrable t ht z integrable
  have integral_eq :
      (∫ s in (0 : ℝ)..t,
        intervalDuhamelIntegrand T f solution.equation.collision_finite t z s) =
      ∫ s in (0 : ℝ)..t, ∫ v₁ : Boltzmann.Velocity d,
        ∫ ω : Boltzmann.HardSphere.CollisionNormal d,
          collisionKernel z.2 v₁ ω *
            ((f s (z.1 - (t - s) • z.2,
                Boltzmann.HardSphere.postVelocity z.2 v₁
                  (ω : Boltzmann.Velocity d))).toReal *
              (f s (z.1 - (t - s) • z.2,
                Boltzmann.HardSphere.postPartnerVelocity z.2 v₁
                  (ω : Boltzmann.Velocity d))).toReal -
              (f s (z.1 - (t - s) • z.2, z.2)).toReal *
                (f s (z.1 - (t - s) • z.2, v₁)).toReal)
          ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact solution.intervalDuhamelIntegrand_eq_signedIntegral t z s
      ⟨hs.1, hs.2.trans ht.2⟩
  rw [integral_eq] at identity
  simpa only [transportDensity, freeTransport, neg_smul, sub_eq_add_neg] using identity

end

end Boltzmann.Kinetic
