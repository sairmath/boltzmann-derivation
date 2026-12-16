module

public import Boltzmann.Estimates.IntervalDuhamelAE
public import Boltzmann.HardSphere.MassConservation
public import Boltzmann.Estimates.CollisionVelocityCancellation

/-!
# Interval-local mass conservation from the essential Maxwellian bound

Source: locked paper 2408.07818v3, complete Definition 1.4 and Theorem 1,
pages 5--7, and Proposition A.1 with its complete proof, pages 188--189.
This is a conditional mass-conservation consumer of the actual AE Duhamel
identity (A.6), with the unchanged full-sphere positive-kernel collision
normalization. It is not a proof of the full estimate (A.5) or Theorem 1.

The initial real density is assumed globally phase-integrable, as is the
actual Duhamel integrand on the mixed restricted-time/phase measure. These
inputs are explicit: a velocity-only Gaussian bound does not control the
infinite spatial volume. Transport integrability, phase integrability of
the time integral, AE-time whole-phase collision integrability, and solution
integrability are all derived. No every-point mild solution or physical
collision finiteness outside the existing solution interval is asserted.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A b : ℝ}

/-- Real phase integrability of initial data is preserved by free transport. -/
theorem integrable_transportDensity_toReal (t : ℝ)
    (hinitial : Integrable (fun z : Boltzmann.PhasePoint d ↦ (initial z).toReal) volume) :
    Integrable (fun z : Boltzmann.PhasePoint d ↦
      (transportDensity t initial z).toReal) volume :=
  (measurePreserving_freeTransport (-t)).integrable_comp_of_integrable hinitial

/-- Mixed time/phase integrability supplies phase integrability of the
time-integrated Duhamel term; no separate summand premise is needed. -/
theorem integrable_intervalDuhamel_timeIntegral
    (finite : IntervalCollisionIntegralsFinite T f)
    {t : ℝ} (ht : 0 ≤ t)
    (hmixed : Integrable
      (fun p : ℝ × Boltzmann.PhasePoint d ↦
        intervalDuhamelIntegrand T f finite t p.2 p.1)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume)) :
    Integrable (fun z : Boltzmann.PhasePoint d ↦
      ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T f finite t z s) volume := by
  simpa only [intervalIntegral.integral_of_le ht, Set.uIoc_of_le ht] using
    hmixed.integral_prod_right

/-- Fubini and the inverse measure-preserving characteristic shear yield
whole-phase collision integrability at almost every integration time.
The ambient statement uses only the existing zero extension outside `[0,T]`. -/
theorem ae_integrable_intervalCollisionOperator_of_mixed
    (finite : IntervalCollisionIntegralsFinite T f) (t : ℝ)
    (hmixed : Integrable
      (fun p : ℝ × Boltzmann.PhasePoint d ↦
        intervalDuhamelIntegrand T f finite t p.2 p.1)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume)) :
    ∀ᵐ s : ℝ ∂volume.restrict (Set.uIoc (0 : ℝ) t),
      Integrable (intervalCollisionOperator T f finite s) volume := by
  filter_upwards [hmixed.prod_right_ae] with s hs
  exact ((measurePreserving_freeTransport (s - t)).integrable_comp_emb
    (freeTransportMeasurableEquiv (s - t)).measurableEmbedding).mp hs

/-- The AE Duhamel identity and the two derived summand estimates give
real phase integrability of the solution at the selected permitted time. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integrable_toReal_of_essSup_of_mixed
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hinitial : Integrable (fun z : Boltzmann.PhasePoint d ↦ (initial z).toReal) volume)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T)
    (hmixed : Integrable
      (fun p : ℝ × Boltzmann.PhasePoint d ↦
        intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume)) :
    Integrable (fun z : Boltzmann.PhasePoint d ↦ (f t z).toReal) volume :=
  ((integrable_transportDensity_toReal t hinitial).add
    (integrable_intervalDuhamel_timeIntegral solution.equation.collision_finite ht.1 hmixed)).congr
      (Filter.EventuallyEq.symm (solution.ae_duhamel_of_essSup hb bound t ht))

private theorem ae_integral_intervalDuhamelIntegrand_eq_zero_of_mixed
    (finite : IntervalCollisionIntegralsFinite T f)
    (hcancel : ∀ s ∈ paperSolutionTimeInterval T,
      Integrable (intervalCollisionOperator T f finite s) volume →
      (∫ z : Boltzmann.PhasePoint d, intervalCollisionOperator T f finite s z) = 0)
    (t : ℝ)
    (hmixed : Integrable
      (fun p : ℝ × Boltzmann.PhasePoint d ↦
        intervalDuhamelIntegrand T f finite t p.2 p.1)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume)) :
    ∀ᵐ s : ℝ ∂volume.restrict (Set.uIoc (0 : ℝ) t),
      (∫ z : Boltzmann.PhasePoint d, intervalDuhamelIntegrand T f finite t z s) = 0 := by
  filter_upwards [ae_integrable_intervalCollisionOperator_of_mixed finite t hmixed]
    with s hs
  rw [show (∫ z : Boltzmann.PhasePoint d,
      intervalDuhamelIntegrand T f finite t z s) =
      ∫ z : Boltzmann.PhasePoint d, intervalCollisionOperator T f finite s z from
    (measurePreserving_freeTransport (s - t)).integral_comp
      (freeTransportMeasurableEquiv (s - t)).measurableEmbedding
      (intervalCollisionOperator T f finite s)]
  by_cases hmem : s ∈ paperSolutionTimeInterval T
  · exact hcancel s hmem hs
  · simp only [intervalCollisionOperator_of_not_mem T f finite s hmem, integral_zero]

/-- Integrating the genuine AE Duhamel formula yields the real mass identity.
The mixed integrability premise covers the actual noncompact phase space. -/
theorem FiniteIntervalClassicalBoltzmannSolution.mass_conservation_of_essSup_of_mixed
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hinitial : Integrable (fun z : Boltzmann.PhasePoint d ↦ (initial z).toReal) volume)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T)
    (hmixed : Integrable
      (fun p : ℝ × Boltzmann.PhasePoint d ↦
        intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume)) :
    (∫ z : Boltzmann.PhasePoint d, (f t z).toReal) =
      ∫ z : Boltzmann.PhasePoint d, (initial z).toReal := by
  have htrans := integrable_transportDensity_toReal t hinitial
  have hduhamel := integrable_intervalDuhamel_timeIntegral
    solution.equation.collision_finite ht.1 hmixed
  have hcancel : ∀ s ∈ paperSolutionTimeInterval T,
      Integrable (intervalCollisionOperator T f solution.equation.collision_finite s) volume →
      (∫ z : Boltzmann.PhasePoint d,
        intervalCollisionOperator T f solution.equation.collision_finite s z) = 0 := by
    intro s hs hint
    change Integrable (fun z : Boltzmann.PhasePoint d ↦
      intervalCollisionOperator T f solution.equation.collision_finite s z) volume at hint
    simp only [intervalCollisionOperator_of_mem T f solution.equation.collision_finite s hs]
      at hint ⊢
    exact integral_collisionOperator_phase_eq_zero_of_essSup
      (solution.measurable_on_interval s hs) hb
      (solution.equation.collision_finite s hs) (bound s hs) hint
  have hzero := ae_integral_intervalDuhamelIntegrand_eq_zero_of_mixed
    solution.equation.collision_finite hcancel t hmixed
  calc
    (∫ z : Boltzmann.PhasePoint d, (f t z).toReal) =
        ∫ z : Boltzmann.PhasePoint d,
          ((transportDensity t initial z).toReal +
            ∫ s in (0 : ℝ)..t,
              intervalDuhamelIntegrand T f solution.equation.collision_finite t z s) :=
      integral_congr_ae (solution.ae_duhamel_of_essSup hb bound t ht)
    _ = (∫ z : Boltzmann.PhasePoint d, (transportDensity t initial z).toReal) +
        ∫ z : Boltzmann.PhasePoint d,
          (∫ s in (0 : ℝ)..t,
            intervalDuhamelIntegrand T f solution.equation.collision_finite t z s) :=
      integral_add htrans hduhamel
    _ = ∫ z : Boltzmann.PhasePoint d, (initial z).toReal := by
      rw [integral_transportDensity_toReal,
        ← intervalIntegral_integral_swap hmixed,
        intervalIntegral.integral_congr_ae_restrict hzero]
      simp only [intervalIntegral.integral_zero, add_zero]

/-- The mass identity in the extended nonnegative density convention.
Pointwise finiteness comes from the existing finite representative, and
real integrability at the selected time is derived from AE Duhamel. -/
theorem FiniteIntervalClassicalBoltzmannSolution.totalMass_of_essSup_of_mixed
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hinitial : Integrable (fun z : Boltzmann.PhasePoint d ↦ (initial z).toReal) volume)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T)
    (hmixed : Integrable
      (fun p : ℝ × Boltzmann.PhasePoint d ↦
        intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume)) :
    totalMass (f t) = totalMass initial := by
  have hzero : (0 : ℝ) ∈ paperSolutionTimeInterval T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hfinite : ∀ z : Boltzmann.PhasePoint d, initial z ≠ ⊤ := by
    rw [← solution.equation.initial_eq]
    exact solution.finite_on_interval 0 hzero
  rw [Boltzmann.HardSphere.totalMass_eq_ofReal_integral
      (solution.finite_on_interval t ht)
      (solution.integrable_toReal_of_essSup_of_mixed hb bound hinitial ht hmixed),
    Boltzmann.HardSphere.totalMass_eq_ofReal_integral hfinite hinitial,
    solution.mass_conservation_of_essSup_of_mixed hb bound hinitial ht hmixed]

/-- Unit initial mass is retained at the selected permitted target time.
The initial real integrability needed by mass conservation follows from
normalization and the existing time-zero measurable representative. -/
theorem FiniteIntervalClassicalBoltzmannSolution.unitMass_of_essSup_of_mixed
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T)
    (hmixed : Integrable
      (fun p : ℝ × Boltzmann.PhasePoint d ↦
        intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume)) :
    totalMass (f t) = 1 := by
  have hzero : (0 : ℝ) ∈ paperSolutionTimeInterval T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hmeasurable : Measurable initial := by
    rw [← solution.equation.initial_eq]
    exact solution.measurable_on_interval 0 hzero
  have hinitial : Integrable (fun z : Boltzmann.PhasePoint d ↦ (initial z).toReal) volume := by
    apply integrable_toReal_of_lintegral_ne_top hmeasurable.aemeasurable
    change totalMass initial ≠ ⊤
    rw [hunit]
    exact ENNReal.one_ne_top
  exact (solution.totalMass_of_essSup_of_mixed hb bound hinitial ht hmixed).trans hunit

end

end Boltzmann.Kinetic
