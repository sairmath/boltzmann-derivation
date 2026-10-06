module

public import Boltzmann.Estimates.CollisionMassBound
public import Boltzmann.Estimates.IntervalMassConservation

/-!
# Mixed Duhamel integrability from finite scalar time mass

Source: locked arXiv:2408.07818v3, complete Definition 1.4 and Theorem 1,
printed pages 5--7, and Proposition A.1 with its proof, pages 188--189.
The actual Duhamel integrand (A.6), positive-part collision kernel, and
unnormalized full-sphere measure are unchanged.

The static collision bound linear in total mass, measure-preserving free
transport, and Tonelli derive actual mixed time/phase integrability from
the scalar nonnegative time integral of total mass. This remaining input
is explicit: no constancy, pointwise-in-time finiteness, or propagation of
mass is inferred from the initial normalization or the essential Gaussian
bound. Physical collision values are used only on the solution interval.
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

/-- The actual mixed Duhamel integrability obligation follows from the
scalar restricted-time integral of total mass, not from an assumed mass
identity or an all-time whole-phase integrability premise. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integrable_intervalDuhamel_of_essSup_of_timeMass_ne_top
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T)
    (hTimeMass : (∫⁻ s : ℝ in Set.uIoc (0 : ℝ) t, totalMass (f s) ∂volume) ≠ ⊤) :
    Integrable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume) := by
  let C : ℝ≥0∞ := 4 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
    ENNReal.ofReal A * gaussianFirstMoment b d
  have hC : C ≠ ⊤ := collisionMassBound_coefficient_ne_top A hb
  have hmeasurable := solution.measurable_jointIntervalDuhamelIntegrand t
  have habs : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      ENNReal.ofReal
        |intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1|) :=
    ENNReal.measurable_ofReal.comp (by
      simpa only [Real.norm_eq_abs] using hmeasurable.norm)
  refine ⟨hmeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  calc
    (∫⁻ p : ℝ × Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1|
        ∂((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume)) =
        ∫⁻ s : ℝ in Set.uIoc (0 : ℝ) t, ∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal
            |intervalDuhamelIntegrand T f solution.equation.collision_finite t z s|
          ∂volume ∂volume := lintegral_prod _ habs.aemeasurable
    _ ≤ ∫⁻ s : ℝ in Set.uIoc (0 : ℝ) t, C * totalMass (f s) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_uIoc] with s hs
      have hsIoc : s ∈ Set.Ioc (0 : ℝ) t := by
        simpa only [Set.uIoc_of_le ht.1] using hs
      have hsT : s ∈ paperSolutionTimeInterval T := ⟨hsIoc.1.le, hsIoc.2.trans ht.2⟩
      have hsmeasurable : Measurable
          (intervalCollisionOperator T f solution.equation.collision_finite s) := by
        have coordinates : Measurable (fun z : Boltzmann.PhasePoint d ↦ (s, z)) := by fun_prop
        exact solution.measurable_jointIntervalCollisionOperator.comp coordinates
      have hsabs : Measurable (fun z : Boltzmann.PhasePoint d ↦
          ENNReal.ofReal |intervalCollisionOperator T f solution.equation.collision_finite s z|) :=
        ENNReal.measurable_ofReal.comp (by
          simpa only [Real.norm_eq_abs] using hsmeasurable.norm)
      calc
        (∫⁻ z : Boltzmann.PhasePoint d,
            ENNReal.ofReal
              |intervalDuhamelIntegrand T f solution.equation.collision_finite t z s|
            ∂volume) =
            ∫⁻ z : Boltzmann.PhasePoint d,
              ENNReal.ofReal
                |intervalCollisionOperator T f solution.equation.collision_finite s z|
              ∂volume :=
          (measurePreserving_freeTransport (s - t)).lintegral_comp hsabs
        _ = ∫⁻ z : Boltzmann.PhasePoint d,
            ENNReal.ofReal |collisionOperator (f s) z.1 z.2
              (solution.equation.collision_finite s hsT z)| ∂volume := by
          apply lintegral_congr
          intro z
          rw [intervalCollisionOperator_of_mem T f solution.equation.collision_finite s hsT]
        _ ≤ C * totalMass (f s) :=
          lintegral_ofReal_abs_collisionOperator_le_mass_of_essSup
            (solution.measurable_on_interval s hsT) hb
            (solution.equation.collision_finite s hsT) (bound s hsT)
    _ = C * (∫⁻ s : ℝ in Set.uIoc (0 : ℝ) t, totalMass (f s) ∂volume) :=
      lintegral_const_mul' C _ hC
    _ < ⊤ := (ENNReal.mul_ne_top hC hTimeMass).lt_top

/-- The real mass identity with scalar time mass as the remaining
space-time hypothesis; mixed Duhamel integrability is derived above. -/
theorem FiniteIntervalClassicalBoltzmannSolution.mass_conservation_of_essSup_of_timeMass_ne_top
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hinitial : Integrable (fun z : Boltzmann.PhasePoint d ↦ (initial z).toReal) volume)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T)
    (hTimeMass : (∫⁻ s : ℝ in Set.uIoc (0 : ℝ) t, totalMass (f s) ∂volume) ≠ ⊤) :
    (∫ z : Boltzmann.PhasePoint d, (f t z).toReal ∂volume) =
      ∫ z : Boltzmann.PhasePoint d, (initial z).toReal ∂volume :=
  solution.mass_conservation_of_essSup_of_mixed hb bound hinitial ht
    (solution.integrable_intervalDuhamel_of_essSup_of_timeMass_ne_top hb bound ht hTimeMass)

/-- Total-mass conservation under the explicit scalar time-mass input. -/
theorem FiniteIntervalClassicalBoltzmannSolution.totalMass_of_essSup_of_timeMass_ne_top
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hinitial : Integrable (fun z : Boltzmann.PhasePoint d ↦ (initial z).toReal) volume)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T)
    (hTimeMass : (∫⁻ s : ℝ in Set.uIoc (0 : ℝ) t, totalMass (f s) ∂volume) ≠ ⊤) :
    totalMass (f t) = totalMass initial :=
  solution.totalMass_of_essSup_of_mixed hb bound hinitial ht
    (solution.integrable_intervalDuhamel_of_essSup_of_timeMass_ne_top hb bound ht hTimeMass)

/-- Unit initial mass is preserved under scalar time-mass finiteness;
normalization still supplies the needed initial real integrability. -/
theorem FiniteIntervalClassicalBoltzmannSolution.unitMass_of_essSup_of_timeMass_ne_top
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T)
    (hTimeMass : (∫⁻ s : ℝ in Set.uIoc (0 : ℝ) t, totalMass (f s) ∂volume) ≠ ⊤) :
    totalMass (f t) = 1 :=
  solution.unitMass_of_essSup_of_mixed hb bound hunit ht
    (solution.integrable_intervalDuhamel_of_essSup_of_timeMass_ne_top hb bound ht hTimeMass)

end

end Boltzmann.Kinetic
