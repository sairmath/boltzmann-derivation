module

public import Boltzmann.Estimates.SpatialWeightedMass
public import Boltzmann.Estimates.SpatialMassWeight
public import Boltzmann.Kinetic.IntervalSolutionJointMeasurable

/-!
# Finite spatially weighted mass on the literal solution interval

This implementation dependency uses the existing spatial localization
weight and the actual density. Joint measurability is obtained only on
the closed solution-time subtype. The essential Gaussian estimate gives
an explicit finite bound uniform in time, so the real weighted mass is
integrable on the time interval without a continuity premise.

No unweighted mass finiteness, initial normalization, Volterra inequality,
or propagation statement is assumed or proved here. Values of the density
outside the supplied solution interval are not constrained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The actual real localization weight is measurable at every scale. -/
theorem measurable_spatialMassWeight (a : ℝ) :
    Measurable (spatialMassWeight (d := d) a) := by
  have continuous : Continuous (spatialMassWeight (d := d) a) := by
    unfold spatialMassWeight
    apply Continuous.rpow_const (by fun_prop)
    intro x
    left
    positivity
  exact continuous.measurable

/-- A positive localization scale has finite nonnegative spatial integral. -/
theorem lintegral_ofReal_spatialMassWeight_ne_top {a : ℝ} (ha : 0 < a) :
    (∫⁻ x : Boltzmann.Position d, ENNReal.ofReal (spatialMassWeight a x) ∂volume) ≠ ⊤ := by
  have finite := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (spatialMassWeight_nonneg (d := d) a))).mp
      (integrable_spatialMassWeight (d := d) ha).hasFiniteIntegral
  exact finite.ne

/-- The exact uniform Gaussian/spatial coefficient is finite; no time or
unweighted mass integral occurs in this coefficient. -/
theorem spatialMassWeight_mass_bound_ne_top (A : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ENNReal.ofReal A * Boltzmann.Estimates.gaussianMass b d *
      (∫⁻ x : Boltzmann.Position d, ENNReal.ofReal (spatialMassWeight a x) ∂volume) ≠ ⊤ :=
  ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Boltzmann.Estimates.gaussianMass_ne_top hb d))
    (lintegral_ofReal_spatialMassWeight_ne_top ha)

variable {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A a b : ℝ}

/-- Integrating a measurable spatial weight against the actual jointly
measurable density gives a measurable mass on the exact time subtype. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_spatialWeightedMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (weight : Boltzmann.Position d → ℝ≥0∞) (hweight : Measurable weight) :
    Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      spatialWeightedMass weight (f s.1)) := by
  have joint : Measurable
      (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × Boltzmann.PhasePoint d =>
        weight p.2.1 * f p.1.1 p.2) :=
    (hweight.comp measurable_snd.fst).mul solution.measurable_jointDensity
  exact joint.lintegral_prod_right'

/-- The literal localized mass has the explicit bound uniform in the
allowed time. Neither positive scale nor finite mass is needed for this
extended-real inequality itself. -/
theorem FiniteIntervalClassicalBoltzmannSolution.spatialMassWeight_mass_le_of_essSup
    (_solution : FiniteIntervalClassicalBoltzmannSolution T initial f) (a : ℝ)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
    spatialWeightedMass (fun x => ENNReal.ofReal (spatialMassWeight a x)) (f s) ≤
      ENNReal.ofReal A * Boltzmann.Estimates.gaussianMass b d *
        (∫⁻ x : Boltzmann.Position d, ENNReal.ofReal (spatialMassWeight a x) ∂volume) :=
  spatialWeightedMass_le_of_essSup _
    (ENNReal.measurable_ofReal.comp (measurable_spatialMassWeight a)) (bound s hs)

/-- Every allowed time has genuinely finite localized mass, from the
positive Gaussian parameter and positive spatial localization scale. -/
theorem FiniteIntervalClassicalBoltzmannSolution.spatialMassWeight_mass_ne_top_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (ha : 0 < a) (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
    spatialWeightedMass (fun x => ENNReal.ofReal (spatialMassWeight a x)) (f s) ≠ ⊤ :=
  ne_top_of_le_ne_top (spatialMassWeight_mass_bound_ne_top A ha hb)
    (solution.spatialMassWeight_mass_le_of_essSup a bound s hs)

/-- The real localized mass is integrable on the closed time interval.
Measurability and the finite uniform bound are both derived, not supplied. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integrableOn_spatialMassWeight_mass_toReal_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (ha : 0 < a) (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A) :
    IntegrableOn (fun s : ℝ =>
      (spatialWeightedMass (fun x => ENNReal.ofReal (spatialMassWeight a x)) (f s)).toReal)
      (Icc 0 T) volume := by
  have measurable := solution.measurable_spatialWeightedMass
    (fun x => ENNReal.ofReal (spatialMassWeight a x))
    (ENNReal.measurable_ofReal.comp (measurable_spatialMassWeight a))
  have realMeasurable : Measurable
      (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
        (spatialWeightedMass (fun x => ENNReal.ofReal (spatialMassWeight a x))
          (f s.1)).toReal) := ENNReal.measurable_toReal.comp measurable
  have aeMeasurable := aemeasurable_restrict_of_measurable_subtype
    (μ := (volume : Measure ℝ)) (s := paperSolutionTimeInterval T)
    (f := fun s : ℝ =>
      (spatialWeightedMass (fun x => ENNReal.ofReal (spatialMassWeight a x)) (f s)).toReal)
    measurableSet_Icc realMeasurable
  let K : ℝ≥0∞ := ENNReal.ofReal A * Boltzmann.Estimates.gaussianMass b d *
    (∫⁻ x : Boltzmann.Position d, ENNReal.ofReal (spatialMassWeight a x) ∂volume)
  apply IntegrableOn.of_bound measure_Icc_lt_top aeMeasurable.aestronglyMeasurable K.toReal
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (spatialMassWeight_mass_bound_ne_top A ha hb)
    (solution.spatialMassWeight_mass_le_of_essSup a bound s hs)

/-- The same actual real mass is interval-integrable up to any allowed
time, including time zero, with no ambient-time regularity assumption. -/
theorem FiniteIntervalClassicalBoltzmannSolution.intervalIntegrable_spatialMassWeight_mass_toReal_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (ha : 0 < a) (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    IntervalIntegrable (fun s : ℝ =>
      (spatialWeightedMass (fun x => ENNReal.ofReal (spatialMassWeight a x)) (f s)).toReal)
      volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  exact (solution.integrableOn_spatialMassWeight_mass_toReal_of_essSup ha hb bound).mono_set
    (Icc_subset_Icc le_rfl ht.2)

end

end Boltzmann.Kinetic
