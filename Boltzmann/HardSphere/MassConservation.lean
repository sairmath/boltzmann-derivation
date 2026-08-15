import Boltzmann.HardSphere.CollisionExchange

/-!
# Mass conservation for a mild solution

The total mass of a mild solution is constant on its interval.  Both halves of
the argument were proved separately -- free transport preserves mass, and the
collision operator integrates to zero -- and this file combines them along the
Duhamel identity.

Combining them needs two things beyond the halves themselves.  The Duhamel
integrand reads the collision operator at the back-transported point, so the
collision half has to be transported to that point first; and the phase integral
has to be interchanged with the Duhamel time integral, which is an interval
integral rather than an integral against a measure.

Everything analytic is a visible hypothesis.  Nothing in this development
constructs a solution or supplies its integrability, so nothing here is derived
from less than it needs.
-/

namespace Boltzmann.HardSphere

open MeasureTheory Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- The phase integral and the Duhamel time integral may be interchanged.

The time integral is an interval integral, so this is Mathlib's mixed Fubini;
the product integrability it needs is an explicit hypothesis. -/
theorem integral_mildDuhamel_swap {f : TimeDependentDensity d}
    (finite : ∀ (s : ℝ) (w : Boltzmann.PhasePoint d),
      CollisionIntegralsFinite (f s) w.1 w.2)
    (t : ℝ)
    (hint : Integrable (Function.uncurry fun (s : ℝ) (z : Boltzmann.PhasePoint d) ↦
        mildDuhamelIntegrand f finite t z s)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume)) :
    (∫ z : Boltzmann.PhasePoint d,
        (∫ s in (0 : ℝ)..t, mildDuhamelIntegrand f finite t z s) ∂volume) =
      ∫ s in (0 : ℝ)..t,
        (∫ z : Boltzmann.PhasePoint d,
          mildDuhamelIntegrand f finite t z s ∂volume) :=
  (intervalIntegral_integral_swap hint).symm

set_option maxHeartbeats 1000000 in
/-- At each time, the Duhamel integrand integrates to zero over phase space.

This is the collision half read at the back-transported point, which is where
the Duhamel integrand evaluates it. -/
theorem integral_mildDuhamelIntegrand_eq_zero {f : TimeDependentDensity d}
    (finite : ∀ (s : ℝ) (w : Boltzmann.PhasePoint d),
      CollisionIntegralsFinite (f s) w.1 w.2)
    (hmeas : ∀ s : ℝ, Measurable (f s))
    (hgainInt : ∀ (s : ℝ) (x : Boltzmann.Position d),
      Integrable (fun v : Boltzmann.Velocity d ↦
        (collisionGain (f s) x v).toReal) volume)
    (hlossInt : ∀ (s : ℝ) (x : Boltzmann.Position d),
      Integrable (fun v : Boltzmann.Velocity d ↦
        (collisionLoss (f s) x v).toReal) volume)
    (hprod : ∀ s : ℝ, Integrable (fun z : Boltzmann.PhasePoint d ↦
      collisionOperator (f s) z.1 z.2 (finite s z)) (volume.prod volume))
    (t s : ℝ) :
    (∫ z : Boltzmann.PhasePoint d,
      mildDuhamelIntegrand f finite t z s ∂volume) = 0 :=
  integral_collisionOperator_backTransport_eq_zero (hmeas s)
    (fun x v ↦ finite s (x, v)) (hgainInt s) (hlossInt s) (hprod s) (-(t - s))

set_option maxHeartbeats 1000000 in
/-- **Mass conservation for a mild solution.**

The total mass at any time of the interval equals the mass of the initial
datum.

The proof is the Duhamel identity integrated over phase space: the transport
term carries the initial mass unchanged, and the collision term vanishes because
its inner integral does at every time.

Every analytic obligation is a visible hypothesis.  Measurability of each time
slice, integrability of the gain and loss terms at each time and position, and
product integrability of the collision operator are what the collision half
needs; the mixed-Fubini integrability is what the interchange needs; and
integrability of the two summands is what splitting the integral needs.  None of
them is supplied by anything in the development, so none is derived here. -/
theorem mildBoltzmannSolution_mass_conservation {T : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d}
    (solution : MildBoltzmannSolution T initial f)
    (hmeas : ∀ s : ℝ, Measurable (f s))
    (hgainInt : ∀ (s : ℝ) (x : Boltzmann.Position d),
      Integrable (fun v : Boltzmann.Velocity d ↦
        (collisionGain (f s) x v).toReal) volume)
    (hlossInt : ∀ (s : ℝ) (x : Boltzmann.Position d),
      Integrable (fun v : Boltzmann.Velocity d ↦
        (collisionLoss (f s) x v).toReal) volume)
    (hprod : ∀ s : ℝ, Integrable (fun z : Boltzmann.PhasePoint d ↦
      collisionOperator (f s) z.1 z.2 (solution.collision_finite s z))
      (volume.prod volume))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hswapInt : Integrable
      (Function.uncurry fun (s : ℝ) (z : Boltzmann.PhasePoint d) ↦
        mildDuhamelIntegrand f solution.collision_finite t z s)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume))
    (htransInt : Integrable (fun z : Boltzmann.PhasePoint d ↦
      (transportDensity t initial z).toReal) volume)
    (hduhInt : Integrable (fun z : Boltzmann.PhasePoint d ↦
      ∫ s in (0 : ℝ)..t, mildDuhamelIntegrand f solution.collision_finite t z s)
      volume) :
    (∫ z : Boltzmann.PhasePoint d, (f t z).toReal ∂volume) =
      ∫ z : Boltzmann.PhasePoint d, (initial z).toReal ∂volume := by
  have pointwise := solution.duhamel t ht
  calc (∫ z : Boltzmann.PhasePoint d, (f t z).toReal ∂volume)
      = ∫ z : Boltzmann.PhasePoint d,
          ((transportDensity t initial z).toReal +
            ∫ s in (0 : ℝ)..t,
              mildDuhamelIntegrand f solution.collision_finite t z s)
          ∂volume :=
        integral_congr_ae (Filter.Eventually.of_forall pointwise)
    _ = (∫ z : Boltzmann.PhasePoint d,
          (transportDensity t initial z).toReal ∂volume) +
        ∫ z : Boltzmann.PhasePoint d,
          (∫ s in (0 : ℝ)..t,
            mildDuhamelIntegrand f solution.collision_finite t z s) ∂volume :=
        integral_add htransInt hduhInt
    _ = ∫ z : Boltzmann.PhasePoint d, (initial z).toReal ∂volume := by
        rw [integral_transportDensity_toReal,
          integral_mildDuhamel_swap solution.collision_finite t hswapInt]
        simp [integral_mildDuhamelIntegrand_eq_zero solution.collision_finite hmeas hgainInt
          hlossInt hprod t]

end

end Boltzmann.HardSphere
