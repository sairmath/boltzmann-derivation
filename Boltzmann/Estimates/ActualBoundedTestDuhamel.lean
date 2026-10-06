module

public import Boltzmann.Estimates.ActualSolutionFreeTransportL1

/-!
# Actual bounded-test Duhamel identity with derived mixed integrability

Source: locked arXiv:2408.07818v3, Definition 1.4 and Theorem 1,
and Proposition A.1 with its complete proof, printed pages 6--7 and
188--189, especially the literal characteristic formula (A.6).

A bounded measurable real test multiplies the actual Duhamel formula.
Mixed time/phase integrability is derived from the existing collision
mass estimate and the already proved scalar time-mass finiteness.
It is not supplied as an extra analytic premise. The actual real
tested density difference is also proved genuinely integrable.

Fubini then identifies its full phase integral with the time integral
of the tested actual collision term along the SAME backward
characteristics. Neither phase volume, the collision kernel nor the
full-sphere normalization is changed. The interval collision operator
is used only at permitted integration times; its existing zero
extension is integration syntax, not a new physical equation.

The test is evaluated at the original terminal phase point throughout.
No characteristic/test substitution, weak-equation axiom, restart,
lattice cover, dimension restriction or initial gradient is assumed.
This identity is not an epsilon-small molecule remainder estimate or
a proof of an unrestricted paper solution-class equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A b B : ℝ}

/-- Actual tested Duhamel mixed integrability is derived from the
equation and initial unit mass; no space-time premise is added. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integrable_testedDuhamel_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (test : Boltzmann.PhasePoint d → ℝ) (measurableTest : Measurable test)
    (boundedTest : ∀ z, |test z| ≤ B)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    Integrable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      test p.2 * intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod volume) := by
  have mixed := solution.integrable_intervalDuhamel_of_essSup_of_timeMass_ne_top
    hb bound ht (solution.lintegral_totalMass_time_ne_top_of_essSup_of_unitMass hb bound hunit ht)
  exact mixed.bdd_mul (measurableTest.comp measurable_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by
      simpa only [Real.norm_eq_abs] using boundedTest p.2)

/-- The original real density difference tested at the original terminal
phase point is genuinely integrable, not interpreted by a default value. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integrable_tested_sub_freeTransport_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (test : Boltzmann.PhasePoint d → ℝ) (measurableTest : Measurable test)
    (boundedTest : ∀ z, |test z| ≤ B)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    Integrable (fun z : Boltzmann.PhasePoint d ↦
      test z * ((f t z).toReal - (initial (freeTransport (-t) z)).toReal)) volume :=
  (solution.integrable_sub_freeTransport_of_essSup_of_unitMass hb bound hunit ht).bdd_mul
    measurableTest.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs] using boundedTest z)

/-- Integrating the actual tested Duhamel formula is justified by derived
mixed integrability. The collision term and terminal test coordinates are
literal, with no new weak-equation or integrability assumption. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integral_testedDuhamel_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (test : Boltzmann.PhasePoint d → ℝ) (measurableTest : Measurable test)
    (boundedTest : ∀ z, |test z| ≤ B)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    (∫ z : Boltzmann.PhasePoint d,
      test z * ((f t z).toReal - (initial (freeTransport (-t) z)).toReal) ∂volume) =
      ∫ r in (0 : ℝ)..t, ∫ z : Boltzmann.PhasePoint d,
        test z * intervalDuhamelIntegrand T f solution.equation.collision_finite t z r ∂volume := by
  have mixed := solution.integrable_testedDuhamel_of_essSup_of_unitMass
    hb bound hunit test measurableTest boundedTest ht
  calc
    (∫ z : Boltzmann.PhasePoint d,
        test z * ((f t z).toReal - (initial (freeTransport (-t) z)).toReal) ∂volume) =
        ∫ z : Boltzmann.PhasePoint d, ∫ r in (0 : ℝ)..t,
          test z * intervalDuhamelIntegrand T f solution.equation.collision_finite t z r := by
      apply integral_congr_ae
      filter_upwards [solution.ae_duhamel_of_essSup hb bound t ht] with z hz
      change test z * ((f t z).toReal - (transportDensity t initial z).toReal) = _
      rw [hz, add_sub_cancel_left, intervalIntegral.integral_const_mul]
    _ = ∫ r in (0 : ℝ)..t, ∫ z : Boltzmann.PhasePoint d,
        test z * intervalDuhamelIntegrand T f solution.equation.collision_finite t z r :=
      (intervalIntegral_integral_swap mixed).symm

end

end Boltzmann.Kinetic
