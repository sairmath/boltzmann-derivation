module

public import Boltzmann.Estimates.PointwiseCandidateDuhamel

/-!
# Genuine time continuity of the collision integral along characteristics

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual Duhamel formula (A.6). The existing exact
characteristic reparameterization removes the target time from the
integrand itself. Actual pointwise Gaussian bounds and joint candidate
measurability prove integrability of this fixed integrand on every
bounded interval; continuity of its genuine primitive then follows.

No continuity of the collision operator in time, candidate equation or
time integrability is assumed. Arbitrary target times use only the
established zero extension of the interval collision operator and do
not assert dynamics outside the physical interval. No velocity
exceptional set is removed and no ordinary norm is propagated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory

noncomputable section

/-- The actual characteristic collision function is integrable on every
bounded time interval, from pointwise Gaussian decay and joint density
measurability, with no candidate equation or integrability premise. -/
theorem intervalIntegrable_intervalCharacteristicCollision_of_pointwise_gaussian
    {d : ℕ} {T A b : ℝ} {f : TimeDependentDensity d}
    (finite : IntervalCollisionIntegralsFinite T f)
    (hf : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ f p.1.1 p.2)) (hb : 0 < b)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (w : Boltzmann.PhasePoint d) (a c : ℝ) :
    IntervalIntegrable (intervalCharacteristicCollision T f finite w) volume a c := by
  have hzero (t : ℝ) :
      IntervalIntegrable (intervalCharacteristicCollision T f finite w) volume 0 t := by
    have h := intervalIntegrable_intervalDuhamelIntegrand_of_pointwise_gaussian
      finite hf hb source t (freeTransport t w)
    simpa only [intervalDuhamelIntegrand_on_characteristic] using h
  exact (hzero a).symm.trans (hzero c)

/-- Following the actual characteristic, the collision time integral has
continuous target-time dependence, including every closed-time endpoint.
No continuity of the time integrand is required. -/
theorem continuous_intervalDuhamelIntegral_on_characteristic_of_pointwise_gaussian
    {d : ℕ} {T A b : ℝ} {f : TimeDependentDensity d}
    (finite : IntervalCollisionIntegralsFinite T f)
    (hf : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ f p.1.1 p.2)) (hb : 0 < b)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (w : Boltzmann.PhasePoint d) :
    Continuous (fun t : ℝ ↦
      ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T f finite t (freeTransport t w) s) := by
  simpa only [intervalDuhamelIntegrand_on_characteristic] using
    intervalIntegral.continuous_primitive
      (intervalIntegrable_intervalCharacteristicCollision_of_pointwise_gaussian
        finite hf hb source w) 0

end

end Boltzmann.Kinetic
