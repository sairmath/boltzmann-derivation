module

public import Boltzmann.Estimates.IntervalUnitMassConsequences

/-!
# Two-time whole-phase L1 control along actual characteristics

Source: locked arXiv:2408.07818v3, complete Definition 1.4 and Theorem 1,
printed pages 6--7, and Proposition A.1 with its complete proof, printed
pages 188--189, especially the actual Duhamel formula (A.6).

The two time-zero Duhamel identities are read on the SAME characteristic.
The earlier identity and its genuine interval integrability are pulled back
by the actual measure-preserving free-transport shear. Their common initial
value cancels, and subtraction of the actual interval integrals produces the
literal integral from `s` to `t`; no time-restarted solution is assumed.
The AE identity is for each fixed pair of times, not one exceptional phase
set chosen simultaneously for all real times.

Tonelli, the actual whole-phase collision-mass bound and derived evolved
unit mass then give the exact elapsed-time coefficient `t - s`, not `t + s`.
All carriers, the full-sphere measure and the positive-part collision kernel
are unchanged. There is no lattice-cover or dimension restriction, initial
gradient assumption, extra space-time integrability or local-Duhamel input.
This O(t-s) estimate does not give an epsilon-small molecule remainder or
close Proposition 6.1 or Theorem 1. The existing finite interval-classical
solution convention remains explicit.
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

/-- Subtract the two actual time-zero Duhamel formulas on the same
characteristic. Both interval integrabilities are derived from the essential
Maxwellian bound. The signed identity permits either ordering of the times. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_characteristicDuhamel_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      (f t z).toReal - (f s (freeTransport (s - t) z)).toReal =
        ∫ r in s..t,
          intervalDuhamelIntegrand T f solution.equation.collision_finite t z r := by
  have initialReader : ∀ z : Boltzmann.PhasePoint d,
      transportDensity s initial (freeTransport (s - t) z) =
        transportDensity t initial z := by
    intro z
    change initial (freeTransport (-s) (freeTransport (s - t) z)) =
      initial (freeTransport (-t) z)
    rw [← freeTransport_add, show -s + (s - t) = -t by ring]
  have integrandReader : ∀ z : Boltzmann.PhasePoint d,
      intervalDuhamelIntegrand T f solution.equation.collision_finite s
          (freeTransport (s - t) z) =
        intervalDuhamelIntegrand T f solution.equation.collision_finite t z := by
    intro z
    funext r
    change intervalCollisionOperator T f solution.equation.collision_finite r
        (freeTransport (r - s) (freeTransport (s - t) z)) =
      intervalCollisionOperator T f solution.equation.collision_finite r
        (freeTransport (r - t) z)
    rw [← freeTransport_add, show r - s + (s - t) = r - t by ring]
  have startIdentity :=
    (measurePreserving_freeTransport (d := d) (s - t)).quasiMeasurePreserving.ae
      (solution.ae_duhamel_of_essSup hb bound s hs)
  have startIntegrability :=
    (measurePreserving_freeTransport (d := d) (s - t)).quasiMeasurePreserving.ae
      (solution.ae_intervalIntegrable_duhamel_of_essSup hb bound s)
  filter_upwards [solution.ae_duhamel_of_essSup hb bound t ht, startIdentity,
    solution.ae_intervalIntegrable_duhamel_of_essSup hb bound t,
    startIntegrability] with z hz hzStart hIntT hIntS
  rw [initialReader z, integrandReader z] at hzStart
  rw [integrandReader z] at hIntS
  calc
    (f t z).toReal - (f s (freeTransport (s - t) z)).toReal =
        (∫ r in (0 : ℝ)..t,
          intervalDuhamelIntegrand T f solution.equation.collision_finite t z r) -
        ∫ r in (0 : ℝ)..s,
          intervalDuhamelIntegrand T f solution.equation.collision_finite t z r := by
      rw [hz, hzStart]
      ring
    _ = ∫ r in s..t,
        intervalDuhamelIntegrand T f solution.equation.collision_finite t z r :=
      intervalIntegral.integral_interval_sub_left hIntT hIntS

/-- The actual two-time characteristic difference has whole-phase L1
bound equal to elapsed time times the original collision-mass coefficient.
The density at the earlier time is the actual evolved density, not supplied
restart data, and its unit mass is derived at each integration time. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lintegral_abs_sub_characteristic_le_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {s t : ℝ} (hs : s ∈ paperSolutionTimeInterval T)
    (ht : t ∈ paperSolutionTimeInterval T) (hst : s ≤ t) :
    (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal |(f t z).toReal - (f s (freeTransport (s - t) z)).toReal|
      ∂volume) ≤
      ENNReal.ofReal (t - s) *
        (4 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
          ENNReal.ofReal A * gaussianFirstMoment b d) := by
  let C : ℝ≥0∞ := 4 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
    ENNReal.ofReal A * gaussianFirstMoment b d
  have each : ∀ r ∈ paperSolutionTimeInterval T,
      (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |intervalDuhamelIntegrand T f solution.equation.collision_finite t z r|
        ∂volume) ≤ C := by
    intro r hr
    have hmeasurable : Measurable
        (intervalCollisionOperator T f solution.equation.collision_finite r) := by
      have coordinates : Measurable (fun z : Boltzmann.PhasePoint d ↦ (r, z)) := by
        fun_prop
      exact solution.measurable_jointIntervalCollisionOperator.comp coordinates
    have habs : Measurable (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal
          |intervalCollisionOperator T f solution.equation.collision_finite r z|) :=
      ENNReal.measurable_ofReal.comp (by
        simpa only [Real.norm_eq_abs] using hmeasurable.norm)
    calc
      (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal
            |intervalDuhamelIntegrand T f solution.equation.collision_finite t z r|
          ∂volume) =
          ∫⁻ z : Boltzmann.PhasePoint d,
            ENNReal.ofReal
              |intervalCollisionOperator T f solution.equation.collision_finite r z|
            ∂volume :=
        (measurePreserving_freeTransport (r - t)).lintegral_comp habs
      _ = ∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal |collisionOperator (f r) z.1 z.2
            (solution.equation.collision_finite r hr z)| ∂volume := by
        apply lintegral_congr
        intro z
        rw [intervalCollisionOperator_of_mem T f solution.equation.collision_finite r hr]
      _ ≤ C * totalMass (f r) :=
        lintegral_ofReal_abs_collisionOperator_le_mass_of_essSup
          (solution.measurable_on_interval r hr) hb
          (solution.equation.collision_finite r hr) (bound r hr)
      _ = C := by
        rw [solution.unitMass_of_essSup_of_unitMass hb bound hunit hr, mul_one]
  have habsJoint : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      ENNReal.ofReal
        |intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1|) :=
    ENNReal.measurable_ofReal.comp (by
      simpa only [Real.norm_eq_abs] using
        (solution.measurable_jointIntervalDuhamelIntegrand t).norm)
  calc
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal |(f t z).toReal - (f s (freeTransport (s - t) z)).toReal|
        ∂volume) ≤
        ∫⁻ z : Boltzmann.PhasePoint d, ∫⁻ r : ℝ in Set.Ioc s t,
          ENNReal.ofReal
            |intervalDuhamelIntegrand T f solution.equation.collision_finite t z r|
          ∂volume ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [solution.ae_characteristicDuhamel_of_essSup hb bound s hs t ht]
        with z hz
      rw [hz, intervalIntegral.integral_of_le hst]
      simpa only [Real.enorm_eq_ofReal_abs] using
        (enorm_integral_le_lintegral_enorm (μ := volume.restrict (Set.Ioc s t))
          (intervalDuhamelIntegrand T f solution.equation.collision_finite t z))
    _ = ∫⁻ r : ℝ in Set.Ioc s t, ∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |intervalDuhamelIntegrand T f solution.equation.collision_finite t z r|
        ∂volume ∂volume :=
      (lintegral_lintegral_swap (μ := volume.restrict (Set.Ioc s t)) (ν := volume)
        (f := fun r z ↦ ENNReal.ofReal
          |intervalDuhamelIntegrand T f solution.equation.collision_finite t z r|)
        habsJoint.aemeasurable).symm
    _ ≤ ∫⁻ _r : ℝ in Set.Ioc s t, C ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
        with r hr
      exact each r ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
    _ = ENNReal.ofReal (t - s) * C := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact mul_comm _ _

/-- The actual two-time characteristic difference is genuinely integrable;
the finite estimate is not a zero-by-default Bochner-integral assertion.
Both endpoints may be zero or equal. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integrable_sub_characteristic_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {s t : ℝ} (hs : s ∈ paperSolutionTimeInterval T)
    (ht : t ∈ paperSolutionTimeInterval T) (hst : s ≤ t) :
    Integrable (fun z : Boltzmann.PhasePoint d ↦
      (f t z).toReal - (f s (freeTransport (s - t) z)).toReal) volume := by
  have hmeasurable : Measurable (fun z : Boltzmann.PhasePoint d ↦
      (f t z).toReal - (f s (freeTransport (s - t) z)).toReal) :=
    (solution.measurable_toReal t ht).sub
      ((solution.measurable_toReal s hs).comp (measurable_freeTransport (s - t)))
  refine ⟨hmeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  exact lt_of_le_of_lt
    (solution.lintegral_abs_sub_characteristic_le_of_essSup_of_unitMass
      hb bound hunit hs ht hst)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (collisionMassBound_coefficient_ne_top A hb)).lt_top

end

end Boltzmann.Kinetic
