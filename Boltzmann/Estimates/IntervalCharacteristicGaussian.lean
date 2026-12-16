module

public import Boltzmann.Kinetic.IntervalSolutionJointMeasurable
public import Boltzmann.Estimates.MaxwellianDensity

/-!
# Almost-everywhere Gaussian control along interval characteristics

Source: locked paper 2408.07818v3, Definition 1.4 and Theorem 1, pages 5--7,
especially the essential bound (1.16), and Proposition A.1, pages 188--189.

The literal density is extended by zero only to express a measurable function
on ambient time and phase space. This does not extend the solution equation.
Measure preservation of each free-transport shear and joint measurability
justify Fubini's exchange of the two almost-everywhere quantifiers. The
conclusion is for almost every characteristic and almost every time, never
for every characteristic. The resulting finite time integral controls the
density itself, not the collision term in Duhamel's formula.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

/-- Zero extension of the restriction to the literal solution interval.
Outside-time values of the original density are not consulted. -/
def intervalRestrictedDensity (T : ℝ) (f : TimeDependentDensity d) :
    TimeDependentDensity d := by
  classical
  exact fun s z ↦ if s ∈ paperSolutionTimeInterval T then f s z else 0

/-- The restricted density is jointly measurable on ambient time and phase
space, without an outside-time regularity assumption. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_intervalRestrictedDensity
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) :
    Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      intervalRestrictedDensity T f p.1 p.2) := by
  classical
  let domain : Set (ℝ × Boltzmann.PhasePoint d) :=
    {p | p.1 ∈ paperSolutionTimeInterval T}
  have hdomain : MeasurableSet domain := measurableSet_Icc.preimage measurable_fst
  refine measurable_of_restrict_of_restrict_compl hdomain ?_ ?_
  · have coordinates : Measurable (fun p : domain ↦
        ((⟨p.1.1, p.2⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), p.1.2)) := by
      fun_prop
    have h := solution.measurable_jointDensity.comp coordinates
    change Measurable (fun p : domain ↦ intervalRestrictedDensity T f p.1.1 p.1.2)
    have identification : (fun p : domain ↦ intervalRestrictedDensity T f p.1.1 p.1.2) =
        fun p : domain ↦ f p.1.1 p.1.2 := by
      funext p
      exact ite_eq_left p.2
    rw [identification]
    exact h
  · have hz : domainᶜ.domRestrict (fun p ↦ intervalRestrictedDensity T f p.1 p.2) =
        fun _ ↦ 0 := by
      funext p
      exact ite_eq_right p.2
    rw [hz]
    exact measurable_const

/-- The zero-extended density evaluated along the actual terminal-time
characteristics is jointly measurable in integration time and phase point. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_intervalCharacteristicDensity
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) (t : ℝ) :
    Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      intervalRestrictedDensity T f p.1 (freeTransport (p.1 - t) p.2)) := by
  have coordinates : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      (p.1, freeTransport (p.1 - t) p.2)) := by
    unfold freeTransport
    fun_prop
  exact solution.measurable_intervalRestrictedDensity.comp coordinates

/-- The per-time essential Maxwellian bound yields Gaussian control for
almost every phase point and almost every time on exactly `[0,T]`. The target
time is arbitrary; the bound is unchanged because transport fixes velocity. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_ae_characteristic_le_gaussian
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    {A beta : ℝ}
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight beta z * f s z)
        volume ≤ ENNReal.ofReal A) (t : ℝ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ∀ᵐ s : ℝ ∂volume.restrict (paperSolutionTimeInterval T),
        f s (freeTransport (s - t) z) ≤
          ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) := by
  have each : ∀ s : ℝ, ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      intervalRestrictedDensity T f s (freeTransport (s - t) z) ≤
        ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) := by
    intro s
    by_cases hs : s ∈ paperSolutionTimeInterval T
    · have h := (measurePreserving_freeTransport (d := d) (s - t)).quasiMeasurePreserving.ae
        (Boltzmann.Estimates.ae_le_gaussian_of_essSup (bound s hs))
      simpa only [intervalRestrictedDensity, ite_eq_left hs, freeTransport_velocity] using h
    · exact Filter.Eventually.of_forall fun z ↦ by
        simp only [intervalRestrictedDensity, ite_eq_right hs, zero_le]
  have measurableBound : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta * ‖p.2.2‖ ^ 2))) := by
    fun_prop
  have hset := measurableSet_le (solution.measurable_intervalCharacteristicDensity t)
    measurableBound
  have reverse := (Measure.ae_ae_comm (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Boltzmann.PhasePoint d))) hset).mp
      (Filter.Eventually.of_forall each)
  filter_upwards [reverse] with z hz
  filter_upwards [ae_restrict_of_ae hz,
    ae_restrict_mem (show MeasurableSet (paperSolutionTimeInterval T) from measurableSet_Icc)]
    with s hs hmem
  simpa only [intervalRestrictedDensity, ite_eq_left hmem] using hs

/-- Integrating the valid almost-everywhere Gaussian bound gives an explicit
finite time-mass bound for the density along almost every characteristic.
This is not a bound on the collision operator or its Duhamel integral. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_lintegral_characteristicDensity_le
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    {A beta : ℝ}
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight beta z * f s z)
        volume ≤ ENNReal.ofReal A) (t : ℝ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      (∫⁻ s in paperSolutionTimeInterval T, f s (freeTransport (s - t) z)) ≤
        (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2))) *
          ENNReal.ofReal T := by
  filter_upwards [solution.ae_ae_characteristic_le_gaussian bound t] with z hz
  calc
    (∫⁻ s in paperSolutionTimeInterval T, f s (freeTransport (s - t) z)) ≤
        ∫⁻ _s in paperSolutionTimeInterval T,
          ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) :=
      lintegral_mono_ae hz
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ,
        paperSolutionTimeInterval, Real.volume_Icc, sub_zero]

/-- The time integral of the original ENNReal density, not a clipped real
representative, is finite on almost every characteristic. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_lintegral_characteristicDensity_ne_top
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    {A beta : ℝ}
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight beta z * f s z)
        volume ≤ ENNReal.ofReal A) (t : ℝ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      (∫⁻ s in paperSolutionTimeInterval T, f s (freeTransport (s - t) z)) ≠ ⊤ := by
  filter_upwards [solution.ae_lintegral_characteristicDensity_le bound t] with z hz
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) hz

end

end Boltzmann.Kinetic
