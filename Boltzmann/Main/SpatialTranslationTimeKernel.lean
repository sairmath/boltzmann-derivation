module

public import Boltzmann.Main.SpatialTranslationEssSup
public import Boltzmann.Estimates.SpatialTranslationParameterMeasurable
public import Boltzmann.Estimates.SingularVolterra

/-!
# Actual spatial translation differences have an integrable singular time kernel

Source: complete locked pages 5--7 and 188--189. The exact source
essential bound gives a uniformly finite actual phase-essential spatial
increment, while the existing finite interval equation supplies its time
measurability. These facts discharge the input assumptions of the genuine
half-singular-kernel integrability theorem.

No desired Volterra inequality, ordinary Bol-norm bound, evolved spatial
regularity, or new representative is assumed. The real essential value
is used only after its finiteness has been proved from the source bound.
All measurability is restricted to the original closed time interval;
no outside-interval solution values are constrained. The t = 0 endpoint
and a zero-length interval are included. Propagation remains unproved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {beta T A : ℝ} {f : TimeDependentDensity d}
  {initial : NonnegativePhaseDensity d}

/-- The actual decreasing-weight phase-essential spatial difference is
finite and its real value lies in the explicit nonnegative source interval. -/
theorem theoremOneDecreasingWeight_spatialDensityIncrement_finite_real_bounds
    (hbeta : 0 < beta) (hT : 0 ≤ T) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (h : Boltzmann.Position d) :
    let D := essSup (fun z : Boltzmann.PhasePoint d =>
      maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
        ENNReal.ofReal |spatialDensityIncrement (f t) h z.1 z.2|) volume
    D ≠ ⊤ ∧ 0 ≤ D.toReal ∧ D.toReal ≤ 2 * max A 0 := by
  dsimp only
  have he := theoremOneDecreasingWeight_spatialDensityIncrement_essSup hbeta hT bound ht h
  have hC : (2 : ℝ≥0∞) * ENNReal.ofReal A ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨ne_top_of_le_ne_top hC he, ENNReal.toReal_nonneg, ?_⟩
  have hr := ENNReal.toReal_mono hC he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal'] using hr

/-- Actual interval-solution measurability suffices for the real translation
essential value on restricted time volume. No spatial regularity is used. -/
theorem theoremOneClassical_aestronglyMeasurable_spatialDensityIncrement_essSup_toReal
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ) (h : Boltzmann.Position d) :
    AEStronglyMeasurable (fun t : ℝ =>
      (essSup (fun z : Boltzmann.PhasePoint d =>
        maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
          ENNReal.ofReal |spatialDensityIncrement (f t) h z.1 z.2|) volume).toReal)
        (volume.restrict (Icc 0 T)) := by
  have hweight : Measurable
      (fun t : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
        theoremOneDecreasingWeight beta T t.1) := by
    unfold theoremOneDecreasingWeight
    fun_prop
  have hm := solution.measurable_toReal_spatialDensityIncrement_essSup
    (theoremOneDecreasingWeight beta T) hweight h
  exact (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hm).aestronglyMeasurable

/-- The original source bound and actual interval equation prove the
half-singular time-product integrability needed by the spatial comparison.
Neither a desired inequality nor a preliminary ordinary norm is supplied. -/
theorem theoremOneClassical_intervalIntegrable_halfSingularKernel_spatialDensityIncrement
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hbeta : 0 < beta) (hT : 0 ≤ T) (bound : maxwellianEssSupBound beta A f T)
    (h : Boltzmann.Position d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s : ℝ =>
      (t - s) ^ (-1 / 2 : ℝ) *
        (essSup (fun z : Boltzmann.PhasePoint d =>
          maxwellianWeight (theoremOneDecreasingWeight beta T s) z *
            ENNReal.ofReal |spatialDensityIncrement (f s) h z.1 z.2|) volume).toReal)
      volume 0 t := by
  apply intervalIntegrable_halfSingularKernel_mul_of_bounded
    (theoremOneClassical_aestronglyMeasurable_spatialDensityIncrement_essSup_toReal solution beta h)
    (M := 2 * max A 0) _ ht
  intro s hs
  exact (theoremOneDecreasingWeight_spatialDensityIncrement_finite_real_bounds
    hbeta hT bound hs h).2

end

end Boltzmann.Main
