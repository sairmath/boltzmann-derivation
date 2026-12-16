module

public import Boltzmann.Estimates.ActualPhysicalL1Continuity

/-!
# Literal integral limits of the actual physical solution slices

Source: locked arXiv:2408.07818v3, complete Definition 1.4, Theorem 1
and Proposition A.1 with its proof, printed pages 6--7 and 188--189,
especially the actual characteristic formula (A.6).

The proved continuity of the actual physical L1 classes implies that
their exact extended distance tends to zero. The standard L1 distance
reader identifies this with the literal whole-phase lower integral of
the absolute difference of the original finite real density values.

For the ordinary real integral, integrability of every absolute difference
is first DERIVED from both actual slices' unit-mass integrability. Only
then is the real integral identified with the lower integral's toReal,
and continuity of toReal at the finite value zero gives the real limit.
No undefined-integral convention is used as a substitute for convergence.

The limit is taken in the ORIGINAL closed solution-time subtype, so it
includes the correct one-sided endpoint limits without extending the
equation. Each base time is fixed separately; no common all-times phase
exceptional set, physical Lipschitz claim, lattice cover, dimension bound,
gradient assumption or restarted solution is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A b : ℝ}

/-- Literal full-phase lower-integral convergence of the original physical
density difference at each fixed admitted time, including the endpoints. -/
theorem FiniteIntervalClassicalBoltzmannSolution.tendsto_lintegral_abs_sub_density_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (s : {t : ℝ // t ∈ paperSolutionTimeInterval T}) :
    Tendsto (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦
      ∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal |(f t.1 z).toReal - (f s.1 z).toReal| ∂volume)
      (nhds s) (nhds (0 : ℝ≥0∞)) := by
  have distanceContinuous : Continuous
      (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦
        edist (solution.densityL1 hb bound hunit t)
          (solution.densityL1 hb bound hunit s)) :=
    (solution.continuous_densityL1 hb bound hunit).edist continuous_const
  have distanceLimit : Tendsto
      (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦
        edist (solution.densityL1 hb bound hunit t)
          (solution.densityL1 hb bound hunit s))
      (nhds s) (nhds (0 : ℝ≥0∞)) := by
    simpa only [edist_self] using distanceContinuous.tendsto s
  dsimp only [FiniteIntervalClassicalBoltzmannSolution.densityL1] at distanceLimit
  simp only [Integrable.edist_toL1_toL1] at distanceLimit
  simpa only [edist_dist, Real.dist_eq] using distanceLimit

/-- Ordinary absolute-integral convergence, after proving genuine
integrability of every difference and the exact real/lower-integral bridge. -/
theorem FiniteIntervalClassicalBoltzmannSolution.tendsto_integral_abs_sub_density_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (s : {t : ℝ // t ∈ paperSolutionTimeInterval T}) :
    Tendsto (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦
      ∫ z : Boltzmann.PhasePoint d,
        |(f t.1 z).toReal - (f s.1 z).toReal| ∂volume)
      (nhds s) (nhds (0 : ℝ)) := by
  have integrableDifference (t : {t : ℝ // t ∈ paperSolutionTimeInterval T}) :
      Integrable (fun z : Boltzmann.PhasePoint d ↦
        |(f t.1 z).toReal - (f s.1 z).toReal|) volume := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      ((solution.integrable_toReal_of_essSup_of_unitMass hb bound hunit t.2).sub
        (solution.integrable_toReal_of_essSup_of_unitMass hb bound hunit s.2)).norm
  have integralReader :
      (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦
        ∫ z : Boltzmann.PhasePoint d,
          |(f t.1 z).toReal - (f s.1 z).toReal| ∂volume) =
      (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦
        (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal |(f t.1 z).toReal - (f s.1 z).toReal| ∂volume).toReal) := by
    funext t
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z ↦ abs_nonneg ((f t.1 z).toReal - (f s.1 z).toReal))
      (integrableDifference t).aestronglyMeasurable
  rw [integralReader]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (solution.tendsto_lintegral_abs_sub_density_of_essSup_of_unitMass hb bound hunit s)

end

end Boltzmann.Kinetic
