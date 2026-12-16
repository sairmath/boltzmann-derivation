module

public import Boltzmann.Kinetic.CollisionSpatialIncrement
public import Boltzmann.Estimates.ParameterizedEssSup
public import Boltzmann.Kinetic.IntervalSolutionJointMeasurable

/-!
# Time measurability of the actual weighted spatial translation difference

Source: complete locked pages 5--7 and 188--189, the unchanged interval
solution and spatial regularity route toward Appendix A. The quantity is
the PHASE ESSENTIAL supremum of the actual weighted real spatial density
increment, not the ordinary Bol norm and not a replacement for it.

Joint measurability yields a measurable parameterized essential supremum.
For an actual finite interval solution, joint density measurability is
derived from its existing equation and measurable slices. Only the
chosen weight's measurability is supplied; no spatial or velocity
regularity, norm finiteness, or time-modulus premise is introduced.
The exact closed-time subtype is retained, including empty/singleton
carriers. Measurability of toReal does not by itself assert finiteness
or justify a lossless conversion; that remains a separate bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {ι : Type*} [MeasurableSpace ι]

/-- The actual weighted spatial increment is jointly measurable whenever
the original density family and its chosen weight are measurable. -/
theorem measurable_weighted_spatialDensityIncrement
    {f : ι → NonnegativePhaseDensity d}
    (hf : Measurable (fun p : ι × Boltzmann.PhasePoint d => f p.1 p.2))
    {beta : ι → ℝ} (hbeta : Measurable beta) (h : Boltzmann.Position d) :
    Measurable (fun p : ι × Boltzmann.PhasePoint d =>
      maxwellianWeight (beta p.1) p.2 *
        ENNReal.ofReal |spatialDensityIncrement (f p.1) h p.2.1 p.2.2|) := by
  have hshift : Measurable (fun p : ι × Boltzmann.PhasePoint d =>
      (p.1, (p.2.1 + h, p.2.2))) := by fun_prop
  have hreal := ENNReal.measurable_toReal.comp hf
  have hdiff := (hreal.comp hshift).sub hreal
  have hw : Measurable (fun p : ι × Boltzmann.PhasePoint d =>
      maxwellianWeight (beta p.1) p.2) := by
    unfold maxwellianWeight
    fun_prop
  exact hw.mul (ENNReal.measurable_ofReal.comp hdiff.abs)

/-- The actual phase-essential translation difference is measurable in
its parameter, without continuity, finite values or a parameter measure. -/
theorem measurable_spatialDensityIncrement_essSup
    {f : ι → NonnegativePhaseDensity d}
    (hf : Measurable (fun p : ι × Boltzmann.PhasePoint d => f p.1 p.2))
    {beta : ι → ℝ} (hbeta : Measurable beta) (h : Boltzmann.Position d) :
    Measurable (fun t : ι =>
      essSup (fun z : Boltzmann.PhasePoint d =>
        maxwellianWeight (beta t) z *
          ENNReal.ofReal |spatialDensityIncrement (f t) h z.1 z.2|) volume) :=
  measurable_parameterized_essSup (ι := ι) (Ω := Boltzmann.PhasePoint d)
    (G := fun p : ι × Boltzmann.PhasePoint d =>
      maxwellianWeight (beta p.1) p.2 *
        ENNReal.ofReal |spatialDensityIncrement (f p.1) h p.2.1 p.2.2|)
    volume (measurable_weighted_spatialDensityIncrement (f := f) hf hbeta h)

end

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

/-- An actual finite interval solution supplies joint measurability of the
original density, so the exact phase-essential increment is time measurable.
No evolved spatial regularity or ordinary Bol norm is assumed. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_spatialDensityIncrement_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ)
    (hbeta : Measurable (fun t : {s : ℝ // s ∈ paperSolutionTimeInterval T} => beta t.1))
    (h : Boltzmann.Position d) :
    Measurable (fun t : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      essSup (fun z : Boltzmann.PhasePoint d =>
        maxwellianWeight (beta t.1) z *
          ENNReal.ofReal |spatialDensityIncrement (f t.1) h z.1 z.2|) volume) :=
  Boltzmann.Estimates.measurable_spatialDensityIncrement_essSup
    (f := fun t : {s : ℝ // s ∈ paperSolutionTimeInterval T} => f t.1)
    solution.measurable_jointDensity hbeta h

/-- The real conversion is measurable as a function on the same time
carrier. Its finiteness and lossless interpretation require a separate bound. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_toReal_spatialDensityIncrement_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ)
    (hbeta : Measurable (fun t : {s : ℝ // s ∈ paperSolutionTimeInterval T} => beta t.1))
    (h : Boltzmann.Position d) :
    Measurable (fun t : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      (essSup (fun z : Boltzmann.PhasePoint d =>
        maxwellianWeight (beta t.1) z *
          ENNReal.ofReal |spatialDensityIncrement (f t.1) h z.1 z.2|) volume).toReal) :=
  ENNReal.measurable_toReal.comp
    (solution.measurable_spatialDensityIncrement_essSup beta hbeta h)

end

end Boltzmann.Kinetic
