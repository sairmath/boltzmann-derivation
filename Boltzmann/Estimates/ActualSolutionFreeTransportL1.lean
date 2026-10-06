module

public import Boltzmann.Estimates.IntervalUnitMassConsequences

/-!
# Actual solution versus free transport in whole-phase L1

Source: locked arXiv:2408.07818v3, complete Definition 1.4 and Theorem 1,
printed pages 6--7, and Proposition A.1 with its complete proof, printed
pages 188--189, especially the literal characteristic formula (A.6).

The actual AE Duhamel identity, whole-phase absolute collision estimate,
measure-preserving characteristic shear and Tonelli give an elapsed-time
bound for the difference between the actual solution and free transport of
its actual initial density. The required evolved unit mass is derived from
the existing interval equation and essential Maxwellian bound, not assumed.
The same estimate proves genuine integrability of this real-valued difference.

The sphere measure is the original unnormalized full-sphere measure and the
Gaussian moment is the existing ordinary-volume first moment. The weight
parameter `b` can be specialized to the source's `2 * beta`. There is no
lattice cover, dimension restriction, initial gradient bound, auxiliary
norm, evolved mass premise, or extra space-time integrability premise.
This is an O(t) estimate for the existing finite interval-classical solution
interface. It is not an epsilon-small estimate for the molecule remainder,
a proof of (A.5), or a closure of Theorem 1 or Proposition 6.1.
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

/-- In every dimension, the literal whole-phase distance from the actual
solution to freely transported initial data is at most elapsed time times
the existing finite collision-mass coefficient. Only the initial unit mass
is a premise; all evolved masses used in the proof are derived. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lintegral_abs_sub_freeTransport_le_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal |(f t z).toReal - (initial (freeTransport (-t) z)).toReal|
      ∂volume) ≤
      ENNReal.ofReal t *
        (4 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
          ENNReal.ofReal A * gaussianFirstMoment b d) := by
  let C : ℝ≥0∞ := 4 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
    ENNReal.ofReal A * gaussianFirstMoment b d
  have each : ∀ s ∈ paperSolutionTimeInterval T,
      (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |intervalDuhamelIntegrand T f solution.equation.collision_finite t z s|
        ∂volume) ≤ C := by
    intro s hs
    have hmeasurable : Measurable
        (intervalCollisionOperator T f solution.equation.collision_finite s) := by
      have coordinates : Measurable (fun z : Boltzmann.PhasePoint d ↦ (s, z)) := by
        fun_prop
      exact solution.measurable_jointIntervalCollisionOperator.comp coordinates
    have habs : Measurable (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal
          |intervalCollisionOperator T f solution.equation.collision_finite s z|) :=
      ENNReal.measurable_ofReal.comp (by
        simpa only [Real.norm_eq_abs] using hmeasurable.norm)
    calc
      (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal
            |intervalDuhamelIntegrand T f solution.equation.collision_finite t z s|
          ∂volume) =
          ∫⁻ z : Boltzmann.PhasePoint d,
            ENNReal.ofReal
              |intervalCollisionOperator T f solution.equation.collision_finite s z|
            ∂volume :=
        (measurePreserving_freeTransport (s - t)).lintegral_comp habs
      _ = ∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal |collisionOperator (f s) z.1 z.2
            (solution.equation.collision_finite s hs z)| ∂volume := by
        apply lintegral_congr
        intro z
        rw [intervalCollisionOperator_of_mem T f solution.equation.collision_finite s hs]
      _ ≤ C * totalMass (f s) :=
        lintegral_ofReal_abs_collisionOperator_le_mass_of_essSup
          (solution.measurable_on_interval s hs) hb
          (solution.equation.collision_finite s hs) (bound s hs)
      _ = C := by
        rw [solution.unitMass_of_essSup_of_unitMass hb bound hunit hs, mul_one]
  have habsJoint : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      ENNReal.ofReal
        |intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1|) :=
    ENNReal.measurable_ofReal.comp (by
      simpa only [Real.norm_eq_abs] using
        (solution.measurable_jointIntervalDuhamelIntegrand t).norm)
  calc
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal |(f t z).toReal - (initial (freeTransport (-t) z)).toReal|
        ∂volume) ≤
        ∫⁻ z : Boltzmann.PhasePoint d, ∫⁻ s : ℝ in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal
            |intervalDuhamelIntegrand T f solution.equation.collision_finite t z s|
          ∂volume ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [solution.ae_duhamel_of_essSup hb bound t ht] with z hz
      change ENNReal.ofReal |(f t z).toReal - (transportDensity t initial z).toReal| ≤ _
      rw [hz, add_sub_cancel_left, intervalIntegral.integral_of_le ht.1]
      simpa only [Real.enorm_eq_ofReal_abs] using
        (enorm_integral_le_lintegral_enorm
          (μ := volume.restrict (Set.Ioc (0 : ℝ) t))
          (intervalDuhamelIntegrand T f solution.equation.collision_finite t z))
    _ = ∫⁻ s : ℝ in Set.Ioc (0 : ℝ) t, ∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |intervalDuhamelIntegrand T f solution.equation.collision_finite t z s|
        ∂volume ∂volume :=
      (lintegral_lintegral_swap
        (μ := volume.restrict (Set.Ioc (0 : ℝ) t)) (ν := volume)
        (f := fun s z ↦ ENNReal.ofReal
          |intervalDuhamelIntegrand T f solution.equation.collision_finite t z s|)
        habsJoint.aemeasurable).symm
    _ ≤ ∫⁻ _s : ℝ in Set.Ioc (0 : ℝ) t, C ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
        with s hs
      exact each s ⟨hs.1.le, hs.2.trans ht.2⟩
    _ = ENNReal.ofReal t * C := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact mul_comm _ _

/-- The preceding bound is a genuine L1 estimate: the actual real solution
minus its freely transported initial density is integrable, including at
time zero. Measurability comes from the actual initial and terminal slices. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integrable_sub_freeTransport_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    Integrable (fun z : Boltzmann.PhasePoint d ↦
      (f t z).toReal - (initial (freeTransport (-t) z)).toReal) volume := by
  have hzero : (0 : ℝ) ∈ paperSolutionTimeInterval T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hinitial : Measurable initial := by
    rw [← solution.equation.initial_eq]
    exact solution.measurable_on_interval 0 hzero
  have hmeasurable : Measurable (fun z : Boltzmann.PhasePoint d ↦
      (f t z).toReal - (initial (freeTransport (-t) z)).toReal) :=
    (solution.measurable_toReal t ht).sub
      ((ENNReal.measurable_toReal.comp hinitial).comp (measurable_freeTransport (-t)))
  refine ⟨hmeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  exact lt_of_le_of_lt
    (solution.lintegral_abs_sub_freeTransport_le_of_essSup_of_unitMass hb bound hunit ht)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (collisionMassBound_coefficient_ne_top A hb)).lt_top

end

end Boltzmann.Kinetic
