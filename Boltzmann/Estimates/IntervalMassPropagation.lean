module

public import Boltzmann.Estimates.IntervalWeightedMass
public import Boltzmann.Estimates.BoundedVolterraGronwall
public import Boltzmann.Estimates.SpatialMassLimit
public import Boltzmann.Estimates.IntervalWeightedVolterra
public import Boltzmann.Estimates.IntervalCollisionMassBound

/-!
# Unit mass propagation from the actual interval equation and Gaussian bound

This composition retains the finite interval-classical solution interface,
the actual collision operator, and the original whole-phase total mass.
The derived localized Volterra inequality and genuine localized time
integrability give a bound uniform in the positive localization scale.
Fatou removes that localization without assuming unweighted mass finite.
The resulting exponential bound then proves finite scalar time mass,
discharging that premise in the existing collision-cancellation theorem.

No continuity of the mass function, desired Volterra inequality, finite
unweighted mass, or scalar time-integrability assumption is added. The
initial unit normalization and essential Gaussian estimate remain explicit.
The finite classical representative convention is not identified here
with every interpretation of the paper's solution class.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A b : ℝ}

/-- The actual whole-phase mass has an exponential bound derived from
localized Volterra comparison and Fatou, without an evolved-mass
finiteness or time-integrability premise. -/
theorem FiniteIntervalClassicalBoltzmannSolution.totalMass_le_exp_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    totalMass (f t) ≤ ENNReal.ofReal (Real.exp
      ((4 * Boltzmann.HardSphere.collisionSphereMeasure d univ * ENNReal.ofReal A *
        exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d).toReal * t)) := by
  let C : ℝ≥0∞ := 4 * Boltzmann.HardSphere.collisionSphereMeasure d univ *
    ENNReal.ofReal A * exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d
  apply totalMass_le_of_spatialWeightedMass_uniform (solution.measurable_on_interval t ht)
  intro a ha
  have comparison := le_exp_of_nonneg_integrable_volterra
    (w := fun s : ℝ =>
      (spatialWeightedMass (fun x => ENNReal.ofReal (spatialMassWeight a x)) (f s)).toReal)
    (T := T) (B := 1) (C := C.toReal) (ht.1.trans ht.2) (by norm_num)
    ENNReal.toReal_nonneg
    (solution.integrableOn_spatialMassWeight_mass_toReal_of_essSup ha.1 hb bound)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun s hs => solution.spatialWeightedMass_toReal_volterra_of_essSup_of_unitMass
      hb ha.1 ha.2 bound hunit s hs)
  have finite := solution.spatialMassWeight_mass_ne_top_of_essSup ha.1 hb bound t ht
  rw [← ENNReal.ofReal_toReal finite]
  apply ENNReal.ofReal_le_ofReal
  simpa only [one_mul] using comparison t ht

/-- Scalar time mass is genuinely finite, from the derived pointwise
exponential bound and the finite time interval, including time zero. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lintegral_totalMass_time_ne_top_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    (∫⁻ s : ℝ in uIoc (0 : ℝ) t, totalMass (f s) ∂volume) ≠ ⊤ := by
  let C : ℝ≥0∞ := 4 * Boltzmann.HardSphere.collisionSphereMeasure d univ *
    ENNReal.ofReal A * exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d
  have bounded : (∫⁻ s : ℝ in uIoc (0 : ℝ) t, totalMass (f s) ∂volume) ≤
      ∫⁻ _s : ℝ in uIoc (0 : ℝ) t, ENNReal.ofReal (Real.exp (C.toReal * T)) ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_uIoc] with s hs
    rw [uIoc_of_le ht.1] at hs
    have hsT : s ∈ paperSolutionTimeInterval T := ⟨hs.1.le, hs.2.trans ht.2⟩
    exact (solution.totalMass_le_exp_of_essSup_of_unitMass hb bound hunit hsT).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hsT.2 ENNReal.toReal_nonneg)))
  apply ne_top_of_le_ne_top ?_ bounded
  rw [lintegral_const, Measure.restrict_apply_univ]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  rw [uIoc_of_le ht.1]
  exact measure_Ioc_lt_top.ne

/-- Unit initial mass is preserved on the actual solution interval.
The scalar time-mass premise of the earlier cancellation consumer is
discharged by the preceding localization and comparison argument. -/
theorem FiniteIntervalClassicalBoltzmannSolution.unitMass_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    totalMass (f t) = 1 :=
  solution.unitMass_of_essSup_of_timeMass_ne_top hb bound hunit ht
    (solution.lintegral_totalMass_time_ne_top_of_essSup_of_unitMass hb bound hunit ht)

end

end Boltzmann.Kinetic
