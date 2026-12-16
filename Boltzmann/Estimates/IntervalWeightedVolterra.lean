module

public import Boltzmann.Estimates.SpatialWeightedGain
public import Boltzmann.Estimates.IntervalWeightedMass
public import Boltzmann.Estimates.IntervalDuhamelAE

/-!
# Actual spatially weighted Volterra estimate

The actual AE Duhamel formula is compared with the nonnegative gain by
integrating the positive part of its already-integrable real collision
term. Tonelli and the uniform shifted-gain estimate give a localized mass
inequality without any assumption of evolved mass finiteness, gain time
integrability, or a desired Volterra bound. Only the literal solution
interval is used; the gain extension is zero outside that interval.

Source context: locked arXiv:2408.07818v3, complete pages 5--7 and 188--189,
including the actual collision normalization and Duhamel formula (A.6).
This is an implementation localization dependency, not the full (A.5).
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory Boltzmann.HardSphere
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A b a : ℝ}

/-- The actual gain, extended by zero without consulting outside-time
physical values. -/
def intervalCollisionGain (T : ℝ) (f : TimeDependentDensity d)
    (s : ℝ) (z : Boltzmann.PhasePoint d) : ℝ≥0∞ := by
  classical
  exact if s ∈ paperSolutionTimeInterval T then collisionGain (f s) z.1 z.2 else 0

private theorem intervalCollisionGain_of_mem (s : ℝ)
    (hs : s ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d) :
    intervalCollisionGain T f s z = collisionGain (f s) z.1 z.2 := by
  simp only [intervalCollisionGain, ite_eq_left hs]

/-- The actual gain extension is jointly measurable. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_jointIntervalCollisionGain
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) :
    Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      intervalCollisionGain T f p.1 p.2) := by
  classical
  let domain : Set (ℝ × Boltzmann.PhasePoint d) :=
    {p | p.1 ∈ paperSolutionTimeInterval T}
  have hdomain : MeasurableSet domain := measurableSet_Icc.preimage measurable_fst
  refine measurable_of_restrict_of_restrict_compl hdomain ?_ ?_
  · have coordinates : Measurable (fun p : domain ↦
        ((⟨p.1.1, p.2⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), p.1.2)) := by
      fun_prop
    have h := solution.measurable_jointCollisionGain.comp coordinates
    change Measurable (fun p : domain ↦ intervalCollisionGain T f p.1.1 p.1.2)
    have identification : (fun p : domain ↦ intervalCollisionGain T f p.1.1 p.1.2) =
        fun p : domain ↦ collisionGain (f p.1.1) p.1.2.1 p.1.2.2 := by
      funext p
      exact intervalCollisionGain_of_mem p.1.1 p.2 p.1.2
    rw [identification]
    exact h
  · have hz : domainᶜ.domRestrict (fun p ↦ intervalCollisionGain T f p.1 p.2) =
        fun _ ↦ 0 := by
      funext p
      change (if p.1.1 ∈ paperSolutionTimeInterval T then _ else _) = 0
      exact ite_eq_right p.2
    rw [hz]
    exact measurable_const

private theorem measurable_gain_characteristic
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) (t : ℝ) :
    Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      intervalCollisionGain T f p.1 (freeTransport (p.1 - t) p.2)) := by
  have coordinates : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      (p.1, freeTransport (p.1 - t) p.2)) := by
    unfold freeTransport
    fun_prop
  exact solution.measurable_jointIntervalCollisionGain.comp coordinates

/-- AE Duhamel is bounded above by the actual nonnegative gain lower
integral. Gain time-integrability is not assumed or inferred from Q. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_density_le_transport_add_lintegral_gain
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      f t z ≤ transportDensity t initial z +
        ∫⁻ s in Set.Ioc 0 t,
          intervalCollisionGain T f s (freeTransport (s - t) z) ∂volume := by
  filter_upwards [solution.ae_duhamel_of_essSup hb bound t ht,
    solution.ae_intervalIntegrable_duhamel_of_essSup hb bound t] with z hidentity hint
  let q := intervalDuhamelIntegrand T f solution.equation.collision_finite t z
  have hq : Integrable q (volume.restrict (Set.Ioc 0 t)) := by
    simpa only [q, Set.uIoc_of_le ht.1, IntegrableOn] using intervalIntegrable_iff.mp hint
  have hp : Integrable (fun s ↦ max (q s) 0) (volume.restrict (Set.Ioc 0 t)) :=
    hq.pos_part
  have hpos : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
      0 ≤ max (q s) 0 := Filter.Eventually.of_forall fun _ ↦ le_max_right _ _
  have hgain : (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (max (q s) 0) ∂volume) ≤
      ∫⁻ s in Set.Ioc 0 t,
        intervalCollisionGain T f s (freeTransport (s - t) z) ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
    have hsT : s ∈ paperSolutionTimeInterval T := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [intervalCollisionGain_of_mem s hsT]
    have hqdef : q s =
        (collisionGain (f s) (freeTransport (s - t) z).1 (freeTransport (s - t) z).2).toReal -
        (collisionLoss (f s) (freeTransport (s - t) z).1 (freeTransport (s - t) z).2).toReal := by
      dsimp only [q, intervalDuhamelIntegrand]
      rw [
        intervalCollisionOperator_of_mem T f solution.equation.collision_finite s hsT]
      rfl
    calc
      ENNReal.ofReal (max (q s) 0) ≤
          ENNReal.ofReal (collisionGain (f s)
            (freeTransport (s - t) z).1 (freeTransport (s - t) z).2).toReal := by
        apply ENNReal.ofReal_le_ofReal
        rw [hqdef]
        exact max_le (sub_le_self _ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      _ = _ := ENNReal.ofReal_toReal
        (solution.equation.collision_finite s hsT (freeTransport (s - t) z)).gain_ne_top
  have hqgain : ENNReal.ofReal (∫ s in Set.Ioc 0 t, q s ∂volume) ≤
      ∫⁻ s in Set.Ioc 0 t,
        intervalCollisionGain T f s (freeTransport (s - t) z) ∂volume := by
    calc
      _ ≤ ENNReal.ofReal (∫ s in Set.Ioc 0 t, max (q s) 0 ∂volume) :=
        ENNReal.ofReal_le_ofReal (integral_mono_ae hq hp
          (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _))
      _ = _ := ofReal_integral_eq_lintegral_ofReal hp hpos
      _ ≤ _ := hgain
  rw [intervalIntegral.integral_of_le ht.1] at hidentity
  calc
    f t z = ENNReal.ofReal (f t z).toReal := (solution.ofReal_toReal t ht z).symm
    _ = ENNReal.ofReal ((transportDensity t initial z).toReal +
        ∫ s in Set.Ioc 0 t, q s ∂volume) := congrArg ENNReal.ofReal hidentity
    _ ≤ ENNReal.ofReal (transportDensity t initial z).toReal +
        ENNReal.ofReal (∫ s in Set.Ioc 0 t, q s ∂volume) := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add ENNReal.ofReal_toReal_le hqgain

/-- The actual extended localized mass satisfies a Volterra inequality.
No finiteness of initial or evolved unweighted mass is needed here. -/
theorem FiniteIntervalClassicalBoltzmannSolution.spatialWeightedMass_volterra_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b) (ha : 0 < a) (haone : a ≤ 1)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) (f t) ≤
      totalMass initial +
        (4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
          exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d) *
        ∫⁻ s in Set.Ioc 0 t,
          spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) (f s) ∂volume := by
  let W : Boltzmann.Position d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (spatialMassWeight a x)
  let C : ℝ≥0∞ := 4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
    exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d
  let G : ℝ → Boltzmann.PhasePoint d → ℝ≥0∞ := fun s z ↦
    intervalCollisionGain T f s (freeTransport (s - t) z)
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp (measurable_spatialMassWeight a)
  have hC : C ≠ ⊤ := exponentialGainMassBound_coefficient_ne_top A _ hb
  have hG : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦ G p.1 p.2) :=
    measurable_gain_characteristic solution t
  have hWG : Measurable (fun p : Boltzmann.PhasePoint d × ℝ ↦ W p.1.1 * G p.2 p.1) :=
    (hW.comp measurable_fst.fst).mul (hG.comp measurable_swap)
  have hinitial : Measurable initial := by
    rw [← solution.equation.initial_eq]
    exact solution.measurable_on_interval 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have htransport : Measurable (fun z : Boltzmann.PhasePoint d ↦
      W z.1 * transportDensity t initial z) :=
    (hW.comp measurable_fst).mul (measurable_transportDensity t hinitial)
  have hinitial_le : (∫⁻ z : Boltzmann.PhasePoint d,
      W z.1 * transportDensity t initial z ∂volume) ≤ totalMass initial := by
    calc
      _ ≤ ∫⁻ z : Boltzmann.PhasePoint d, transportDensity t initial z ∂volume := by
        apply lintegral_mono
        intro z
        have hWone : W z.1 ≤ 1 := by
          simpa only [ENNReal.ofReal_one] using
            ENNReal.ofReal_le_ofReal (spatialMassWeight_le_one a z.1)
        simpa only [one_mul] using mul_le_mul' hWone (le_refl (transportDensity t initial z))
      _ = _ := totalMass_transportDensity t hinitial
  have hgain_le : (∫⁻ z : Boltzmann.PhasePoint d,
      W z.1 * (∫⁻ s in Set.Ioc 0 t, G s z ∂volume) ∂volume) ≤
      C * ∫⁻ s in Set.Ioc 0 t, spatialWeightedMass W (f s) ∂volume := by
    calc
      _ = ∫⁻ z : Boltzmann.PhasePoint d, ∫⁻ s in Set.Ioc 0 t,
          W z.1 * G s z ∂volume ∂volume := by
        apply lintegral_congr
        intro z
        exact (lintegral_const_mul' (W z.1) _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ s in Set.Ioc 0 t, ∫⁻ z : Boltzmann.PhasePoint d,
          W z.1 * G s z ∂volume ∂volume :=
        lintegral_lintegral_swap hWG.aemeasurable
      _ ≤ ∫⁻ s in Set.Ioc 0 t, C * spatialWeightedMass W (f s) ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
        have hsT : s ∈ paperSolutionTimeInterval T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hr : |s - t| ≤ T := by
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
          linarith [hs.1, ht.2]
        simpa only [G, intervalCollisionGain_of_mem s hsT] using
          lintegral_spatialMassWeight_mul_collisionGain_freeTransport_le
            (solution.measurable_on_interval s hsT) hb ha haone hr (bound s hsT)
      _ = _ := lintegral_const_mul' C _ hC
  calc
    spatialWeightedMass W (f t) ≤
        ∫⁻ z : Boltzmann.PhasePoint d,
          W z.1 * (transportDensity t initial z + ∫⁻ s in Set.Ioc 0 t, G s z ∂volume) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [solution.ae_density_le_transport_add_lintegral_gain hb bound t ht] with z hz
      exact mul_le_mul' le_rfl hz
    _ = (∫⁻ z : Boltzmann.PhasePoint d, W z.1 * transportDensity t initial z ∂volume) +
        ∫⁻ z : Boltzmann.PhasePoint d, W z.1 * (∫⁻ s in Set.Ioc 0 t, G s z ∂volume) ∂volume := by
      simp only [mul_add]
      exact lintegral_add_left htransport _
    _ ≤ _ := add_le_add hinitial_le hgain_le

private theorem lintegral_weightedMass_eq_ofReal_intervalIntegral
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b) (ha : 0 < a)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    (∫⁻ s in Set.Ioc 0 t,
      spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) (f s) ∂volume) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t,
        (spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) (f s)).toReal) := by
  let W : Boltzmann.Position d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (spatialMassWeight a x)
  have hint : Integrable (fun s ↦ (spatialWeightedMass W (f s)).toReal)
      (volume.restrict (Set.Ioc 0 t)) := by
    simpa only [W, Set.uIoc_of_le ht.1, IntegrableOn] using intervalIntegrable_iff.mp
      (solution.intervalIntegrable_spatialMassWeight_mass_toReal_of_essSup ha hb bound ht)
  rw [intervalIntegral.integral_of_le ht.1]
  symm
  calc
    _ = ∫⁻ s in Set.Ioc 0 t,
        ENNReal.ofReal (spatialWeightedMass W (f s)).toReal ∂volume :=
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
      exact ENNReal.ofReal_toReal
        (solution.spatialMassWeight_mass_ne_top_of_essSup ha hb bound s
          ⟨hs.1.le, hs.2.trans ht.2⟩)

/-- Real weighted Volterra inequality for finite initial mass. All localized
time integrability and finiteness are derived from the supplied Gaussian bound. -/
theorem FiniteIntervalClassicalBoltzmannSolution.spatialWeightedMass_toReal_volterra_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b) (ha : 0 < a) (haone : a ≤ 1)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hinitial : totalMass initial ≠ ⊤)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    (spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) (f t)).toReal ≤
      (totalMass initial).toReal +
        (4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
          exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d).toReal *
        ∫ s in (0 : ℝ)..t,
          (spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) (f s)).toReal := by
  have h := solution.spatialWeightedMass_volterra_of_essSup hb ha haone bound t ht
  rw [lintegral_weightedMass_eq_ofReal_intervalIntegral solution hb ha bound t ht] at h
  have hC := exponentialGainMassBound_coefficient_ne_top (d := d) A (((d : ℝ) + 1) * T) hb
  have htime : 0 ≤ ∫ s in (0 : ℝ)..t,
      (spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) (f s)).toReal := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hterm : (4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
      exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d) *
      ENNReal.ofReal (∫ s in (0 : ℝ)..t,
        (spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) (f s)).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hrhs := ENNReal.add_ne_top.mpr ⟨hinitial, hterm⟩
  have hreal := ENNReal.toReal_mono hrhs h
  simpa only [ENNReal.toReal_add hinitial hterm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal htime] using hreal

/-- The normalized actual localized mass satisfies the real inequality
needed for Gronwall, without assuming continuity or any evolved mass bound. -/
theorem FiniteIntervalClassicalBoltzmannSolution.spatialWeightedMass_toReal_volterra_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b) (ha : 0 < a) (haone : a ≤ 1)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    (spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) (f t)).toReal ≤
      1 + (4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
          exponentialGaussianFirstMoment b (((d : ℝ) + 1) * T) d).toReal *
        ∫ s in (0 : ℝ)..t,
          (spatialWeightedMass (fun x ↦ ENNReal.ofReal (spatialMassWeight a x)) (f s)).toReal := by
  have hinitial : totalMass initial ≠ ⊤ := by rw [hunit]; exact ENNReal.one_ne_top
  simpa only [hunit, ENNReal.toReal_one] using
    solution.spatialWeightedMass_toReal_volterra_of_essSup hb ha haone bound hinitial t ht

end

end Boltzmann.Kinetic
