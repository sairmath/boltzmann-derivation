module

public import Boltzmann.Estimates.CollisionGaussianAE
public import Boltzmann.Kinetic.IntervalDuhamelMeasurable
public import Boltzmann.Kinetic.IntervalDuhamelSignedIntegral

/-!
# Almost-everywhere Duhamel integrability from the essential Maxwellian bound

Source: locked paper 2408.07818v3, complete Definition 1.4 and Theorem 1,
pages 5--7, and Proposition A.1 with its complete proof, pages 188--189,
especially the actual collision formula (1.13) and Duhamel formula (A.6).

The existing interval collision operator is extended by zero only for
integration syntax, without consulting physical collision values outside
the solution interval. Joint measurability and measure preservation of each
free-transport shear allow the per-time phase-almost-everywhere bound to be
exchanged into a bound at almost every phase point for almost every time.
Its finite velocity-only majorant is constant along each characteristic.

Dominating on the exact finite measure restricted to `uIoc 0 t` gives actual
interval integrability without a new analytical premise. The existing FTC
and signed-collision representation then give the actual Duhamel identities
at each permitted target time, for almost every phase point. The exceptional
phase set may depend on the target time. No every-point mild-solution field,
uncountable intersection of full-measure sets, or outside-time equation is
asserted. The source weight `2 * beta` is supplied by specialization of `b`.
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

/-- The actual interval collision operator has a jointly measurable zero
extension. Its outside-interval branch forms no physical collision value. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_jointIntervalCollisionOperator
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) :
    Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      intervalCollisionOperator T f solution.equation.collision_finite p.1 p.2) := by
  classical
  let domain : Set (ℝ × Boltzmann.PhasePoint d) :=
    {p | p.1 ∈ paperSolutionTimeInterval T}
  have hdomain : MeasurableSet domain := measurableSet_Icc.preimage measurable_fst
  refine measurable_of_restrict_of_restrict_compl hdomain ?_ ?_
  · have coordinates : Measurable (fun p : domain ↦
        ((⟨p.1.1, p.2⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), p.1.2)) := by
      fun_prop
    have h := solution.measurable_jointCollisionOperator.comp coordinates
    change Measurable (fun p : domain ↦
      intervalCollisionOperator T f solution.equation.collision_finite p.1.1 p.1.2)
    have identification : (fun p : domain ↦
        intervalCollisionOperator T f solution.equation.collision_finite p.1.1 p.1.2) =
        fun p : domain ↦ collisionOperator (f p.1.1) p.1.2.1 p.1.2.2
          (solution.equation.collision_finite p.1.1 p.2 p.1.2) := by
      funext p
      exact intervalCollisionOperator_of_mem T f solution.equation.collision_finite
        p.1.1 p.2 p.1.2
    rw [identification]
    exact h
  · have hz : domainᶜ.domRestrict (fun p ↦
        intervalCollisionOperator T f solution.equation.collision_finite p.1 p.2) =
        fun _ ↦ 0 := by
      funext p
      exact intervalCollisionOperator_of_not_mem T f solution.equation.collision_finite
        p.1.1 p.2 p.1.2
    rw [hz]
    exact measurable_const

/-- The actual backward-characteristic Duhamel integrand is jointly
measurable in integration time and phase point for each fixed target time. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_jointIntervalDuhamelIntegrand
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) (t : ℝ) :
    Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1) := by
  have coordinates : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      (p.1, freeTransport (p.1 - t) p.2)) := by
    unfold freeTransport
    fun_prop
  exact solution.measurable_jointIntervalCollisionOperator.comp coordinates

/-- The per-time essential bound controls the actual Duhamel integrand at
almost every phase point for almost every ambient integration time. Outside
the solution interval this is solely the zero-extension branch. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_ae_abs_intervalDuhamelIntegrand_le_gaussianMajorant
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A) (t : ℝ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume, ∀ᵐ s : ℝ ∂volume,
      |intervalDuhamelIntegrand T f solution.equation.collision_finite t z s| ≤
        (gaussianCollisionMajorant A b z.2).toReal := by
  have each : ∀ s : ℝ, ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      |intervalDuhamelIntegrand T f solution.equation.collision_finite t z s| ≤
        (gaussianCollisionMajorant A b z.2).toReal := by
    intro s
    by_cases hs : s ∈ paperSolutionTimeInterval T
    · have h := (measurePreserving_freeTransport (d := d) (s - t)).quasiMeasurePreserving.ae
        (ae_abs_collisionOperator_le_gaussianMajorant_of_essSup
          (solution.measurable_on_interval s hs) hb
          (solution.equation.collision_finite s hs) (bound s hs))
      simpa only [intervalDuhamelIntegrand,
        intervalCollisionOperator_of_mem T f solution.equation.collision_finite s hs,
        freeTransport_velocity] using h
    · exact Filter.Eventually.of_forall fun z ↦ by
        rw [intervalDuhamelIntegrand,
          intervalCollisionOperator_of_not_mem T f solution.equation.collision_finite s hs,
          abs_zero]
        exact ENNReal.toReal_nonneg
  have velocityCoordinates : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦ p.2.2) := by
    fun_prop
  have measurableBound : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      (gaussianCollisionMajorant A b p.2.2).toReal) :=
    (ENNReal.measurable_toReal.comp (measurable_gaussianCollisionMajorant (d := d) A b)).comp
      velocityCoordinates
  have measurableAbs : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      |intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1|) := by
    simpa only [Real.norm_eq_abs] using
      (solution.measurable_jointIntervalDuhamelIntegrand t).norm
  exact (Measure.ae_ae_comm (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Boltzmann.PhasePoint d)))
    (measurableSet_le measurableAbs measurableBound)).mp (Filter.Eventually.of_forall each)

/-- The finite velocity-only majorant yields interval integrability for
almost every phase point. This holds for any finite target time as a fact
about the integration extension; physical identities below retain `[0,T]`. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_intervalIntegrable_duhamel_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A) (t : ℝ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      IntervalIntegrable
        (intervalDuhamelIntegrand T f solution.equation.collision_finite t z) volume 0 t := by
  filter_upwards [solution.ae_ae_abs_intervalDuhamelIntegrand_le_gaussianMajorant hb bound t]
    with z hz
  rw [intervalIntegrable_iff]
  have constant : IntervalIntegrable
      (fun _ : ℝ ↦ (gaussianCollisionMajorant A b z.2).toReal) volume 0 t :=
    intervalIntegrable_const
  apply (intervalIntegrable_iff.mp constant).mono'
    (solution.equation.measurable_intervalDuhamelIntegrand t z).aestronglyMeasurable
  simpa only [Real.norm_eq_abs] using
    (ae_restrict_of_ae hz : ∀ᵐ s : ℝ ∂volume.restrict (Set.uIoc 0 t),
      |intervalDuhamelIntegrand T f solution.equation.collision_finite t z s| ≤
        (gaussianCollisionMajorant A b z.2).toReal)

/-- The existing characteristic FTC now gives the actual Duhamel identity
for almost every phase point, with no separate time-integrability premise. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_duhamel_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      (f t z).toReal = (transportDensity t initial z).toReal +
        ∫ s in (0 : ℝ)..t,
          intervalDuhamelIntegrand T f solution.equation.collision_finite t z s := by
  filter_upwards [solution.ae_intervalIntegrable_duhamel_of_essSup hb bound t] with z hz
  exact solution.equation.duhamel_of_intervalIntegrable t ht z hz

/-- Equation (A.6) with its literal signed velocity/full-sphere integrals,
for almost every phase point at each permitted target time. All density
values, characteristic positions, and collision normalization are unchanged. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_duhamel_signedIntegral_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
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
  filter_upwards [solution.ae_intervalIntegrable_duhamel_of_essSup hb bound t] with z hz
  exact solution.duhamel_signedIntegral t ht z hz

end

end Boltzmann.Kinetic
