module

public import Boltzmann.Estimates.FixedVelocityDuhamelOfEssSup
public import Boltzmann.Estimates.FixedVelocitySpatialIncrementCollision
public import Boltzmann.Estimates.SpatialTranslationDuhamel
public import Boltzmann.Estimates.IntegralEssSup
public import Boltzmann.Kinetic.StandingBound
public import Boltzmann.Estimates.SpatialEssentialIncrementTime

/-!
# Actual all-velocity spatial-essential increment Volterra comparison

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original finite interval-classical solution is unchanged.
The scalar size is literally every velocity outside the spatial essential
supremum of its actual real spatial increment, not a phase essential
supremum, ordinary Bol norm, or replacement representative.

The finite background amplitude is the genuine all-velocity spatial-AE
Gaussian preliminary amplitude. It is not forced to equal the original
phase-essential source amplitude at exceptional incoming velocities.
Measurable spatial/velocity Fubini and the positive lower weight derive
the fixed-weight phase bound needed by the proved fixed-velocity Duhamel
theorem. Both actual translated time integrabilities precede subtraction
of their original FTC identities.

The essential-integral inequality is used separately for each fixed
velocity, on full spatial volume. Actual collision increment localization
and the true null endpoint removal give the displayed four-term singular
coefficient. No uncountable supremum/integral identity is asserted.
The real conclusion separately uses the genuine preliminary finiteness
and half-singular time integrability of the actual increment size.
No desired modulus, evolution inequality, spatial or velocity regularity,
finite ordinary norm, or outside-time equation is assumed. Zero target
time and a singleton physical time interval are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Boltzmann.Estimates
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

private theorem phase_essSup_le_of_forall_velocity_ae_weighted_cap
    {g : NonnegativePhaseDensity d} (hg : Measurable g) {b eta : ℝ}
    (hlower : b ≤ eta) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (source : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight eta (x, v) * g (x, v) ≤ C) :
    essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * g z) volume ≤
      ENNReal.ofReal C.toReal := by
  have hw : Measurable (maxwellianWeight (d := d) b) := by
    unfold maxwellianWeight
    fun_prop
  have hm : MeasurableSet {p : Boltzmann.Position d × Boltzmann.Velocity d |
      maxwellianWeight b p * g p ≤ C} := measurableSet_le (hw.mul hg) measurable_const
  have horder : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∀ᵐ x : Boltzmann.Position d ∂volume, maxwellianWeight b (x, v) * g (x, v) ≤ C := by
    apply Filter.Eventually.of_forall
    intro v
    filter_upwards [source v] with x hx
    exact (mul_le_mul' (maxwellianWeight_mono_beta hlower (x, v)) le_rfl).trans hx
  have hphase : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume, maxwellianWeight b z * g z ≤ C := by
    rw [Boltzmann.phasePoint_volume_eq_prod]
    exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr horder)
  rw [ENNReal.ofReal_toReal hC]
  exact essSup_le_of_ae_le _ hphase

private theorem forall_velocity_ae_position_spatialIncrement_duhamel
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) {b A : ℝ} (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (h : Boltzmann.Position d) (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T)
    (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      spatialDensityIncrement (f t) h x v =
        spatialDensityIncrement initial h (x - t • v) v +
          ∫ s in (0 : ℝ)..t,
            intervalDuhamelIntegrand T f solution.equation.collision_finite t (x + h, v) s -
              intervalDuhamelIntegrand T f solution.equation.collision_finite t (x, v) s := by
  have hI := solution.forall_velocity_ae_position_intervalIntegrable_duhamel_of_essSup
    hd hb bound t ht v
  have hIs := (measurePreserving_add_right
    (volume : Measure (Boltzmann.Position d)) h).quasiMeasurePreserving.ae hI
  have hF := solution.forall_velocity_ae_position_duhamel_of_essSup hd hb bound t ht v
  have hFs := (measurePreserving_add_right
    (volume : Measure (Boltzmann.Position d)) h).quasiMeasurePreserving.ae hF
  filter_upwards [hI, hIs, hF, hFs] with x hIx hIsx hx hxs
  rw [intervalIntegral.integral_sub hIsx hIx]
  simp only [transportDensity_apply, freeTransport, neg_smul, ← sub_eq_add_neg] at hx hxs
  have hpos : x + h - t • v = x - t • v + h := by abel
  rw [hpos] at hxs
  unfold spatialDensityIncrement
  rw [hxs, hx]
  ring

private theorem essSup_position_weighted_spatialDuhamelDifference_le
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    {eta : ℝ → ℝ} {b c : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hc : 0 < c)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, maxwellianWeight (eta s) (x, v) * f s (x, v) ≤ C)
    (h : Boltzmann.Position d) {s t : ℝ} (hs : s ∈ Ioo 0 t)
    (ht : t ∈ paperSolutionTimeInterval T) (hbase : b ≤ eta t)
    (hdecay : eta t - eta s ≤ -(c * (t - s))) (v : Boltzmann.Velocity d) :
    essSup (fun x : Boltzmann.Position d => maxwellianWeight (eta t) (x, v) *
      ENNReal.ofReal |intervalDuhamelIntegrand T f solution.equation.collision_finite t (x + h, v) s -
        intervalDuhamelIntegrand T f solution.equation.collision_finite t (x, v) s|) volume ≤
      collisionIncrementGaussianCoefficient b C.toReal c d * ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) *
        ⨆ u : Boltzmann.Velocity d, essSup (fun y : Boltzmann.Position d =>
          maxwellianWeight (eta s) (y, u) * ENNReal.ofReal |spatialDensityIncrement (f s) h y u|) volume := by
  have hsT : s ∈ paperSolutionTimeInterval T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hr : 0 < t - s := sub_pos.mpr hs.2
  have hstatic := forall_velocity_ae_position_maxwellianWeight_mul_abs_collisionOperator_spatial_sub_le
    hbase hc hr hdecay (solution.measurable_on_interval s hsT) (source s hsT) h v
  have hshift := (measurePreserving_add_right
    (volume : Measure (Boltzmann.Position d)) (-((t - s) • v))).quasiMeasurePreserving.ae hstatic
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hshift] with x hx
  rw [intervalDuhamelIntegrand_spatial_sub_eq_collisionOperator
    T f solution.equation.collision_finite t (x, v) h s hsT]
  have hpoint := hx
    (solution.equation.collision_finite s hsT (x - (t - s) • v, v))
    (solution.equation.collision_finite s hsT (x - (t - s) • v + h, v))
  calc
    _ ≤ collisionLocalizationMass b d * ENNReal.ofReal (2 / Real.sqrt (c * (t - s))) *
        (4 * C * ⨆ u : Boltzmann.Velocity d, essSup (fun y : Boltzmann.Position d =>
          maxwellianWeight (eta s) (y, u) * ENNReal.ofReal |spatialDensityIncrement (f s) h y u|) volume) := hpoint
    _ = (4 * collisionLocalizationMass b d * ENNReal.ofReal C.toReal *
        ENNReal.ofReal (2 / Real.sqrt (c * (t - s)))) *
        (⨆ u : Boltzmann.Velocity d, essSup (fun y : Boltzmann.Position d =>
          maxwellianWeight (eta s) (y, u) * ENNReal.ofReal |spatialDensityIncrement (f s) h y u|) volume) := by
      rw [ENNReal.ofReal_toReal hC]
      ring
    _ = _ := by
      rw [collisionIncrementGaussianCoefficient_mul_time_rpow b C.toReal hc.le hr]
      norm_num

/-- The original all-velocity spatial-essential increment obeys the
actual extended singular Volterra inequality. Its initial term is the
literal initial increment at eta(0), not a supplied desired modulus.
The finite background amplitude is kept distinct from the phase source amplitude. -/
theorem FiniteIntervalClassicalBoltzmannSolution.iSup_essSup_position_spatialDensityIncrement_volterra_of_forall_velocity_ae_bound
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (eta : ℝ → ℝ) (hlower : ∀ s ∈ paperSolutionTimeInterval T, b ≤ eta s)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, maxwellianWeight (eta s) (x, v) * f s (x, v) ≤ C)
    (h : Boltzmann.Position d) (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T)
    (hdecay : ∀ s ∈ Ico 0 t, eta t - eta s ≤ -(c * (t - s))) :
    (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
      maxwellianWeight (eta t) (x, v) * ENNReal.ofReal |spatialDensityIncrement (f t) h x v|) volume) ≤
      (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
        maxwellianWeight (eta 0) (x, v) * ENNReal.ofReal |spatialDensityIncrement initial h x v|) volume) +
      collisionIncrementGaussianCoefficient b C.toReal c d *
        ∫⁻ s in Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) *
          ⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
            maxwellianWeight (eta s) (x, v) * ENNReal.ofReal |spatialDensityIncrement (f s) h x v|) volume := by
  let D (s : ℝ) := ⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
    maxwellianWeight (eta s) (x, v) * ENNReal.ofReal |spatialDensityIncrement (f s) h x v|) volume
  let Dzero := ⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
    maxwellianWeight (eta 0) (x, v) * ENNReal.ofReal |spatialDensityIncrement initial h x v|) volume
  let K := collisionIncrementGaussianCoefficient b C.toReal c d
  have hK : K ≠ ⊤ := collisionIncrementGaussianCoefficient_ne_top hb C.toReal c
  have hfixed : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal C.toReal :=
    fun s hs => phase_essSup_le_of_forall_velocity_ae_weighted_cap
      (solution.measurable_on_interval s hs) (hlower s hs) hC (source s hs)
  have hweight0 : eta t ≤ eta 0 := by
    by_cases ht0 : t = 0
    · simp only [ht0, le_refl]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h := hdecay 0 ⟨le_rfl, htpos⟩
      have hct : 0 ≤ c * t := mul_nonneg hc.le ht.1
      simp only [sub_zero] at h
      linarith
  apply iSup_le
  intro v
  let W : Boltzmann.Position d → ℝ≥0∞ := fun x => maxwellianWeight (eta t) (x, v)
  let H : ℝ × Boltzmann.Position d → ℝ := fun p =>
    intervalDuhamelIntegrand T f solution.equation.collision_finite t (p.2 + h, v) p.1 -
      intervalDuhamelIntegrand T f solution.equation.collision_finite t (p.2, v) p.1
  let J : Boltzmann.Position d → ℝ≥0∞ := fun x => W x * ENNReal.ofReal |∫ s in (0 : ℝ)..t, H (s, x)|
  have hH : Measurable H := by
    have hs : Measurable (fun p : ℝ × Boltzmann.Position d => (p.1, (p.2 + h, v))) := by fun_prop
    have hb : Measurable (fun p : ℝ × Boltzmann.Position d => (p.1, (p.2, v))) := by fun_prop
    exact ((solution.measurable_jointIntervalDuhamelIntegrand t).comp hs).sub
      ((solution.measurable_jointIntervalDuhamelIntegrand t).comp hb)
  have hW : Measurable W := by unfold W maxwellianWeight; fun_prop
  have hJ : essSup J volume ≤ K * ∫⁻ s in Ioc 0 t,
      ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * D s := by
    calc
      _ ≤ ∫⁻ s in Ioc 0 t, essSup (fun x : Boltzmann.Position d =>
          W x * ENNReal.ofReal |H (s, x)|) volume := by
        simpa only [J, intervalIntegral.integral_of_le ht.1] using
          essSup_weighted_abs_integral_le_lintegral_essSup
            (volume.restrict (Ioc 0 t)) (volume : Measure (Boltzmann.Position d))
            hH hW (fun _ => ENNReal.ofReal_ne_top)
      _ ≤ ∫⁻ s in Ioc 0 t, K * (ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * D s) := by
        apply lintegral_mono_ae
        rw [← restrict_Ioo_eq_restrict_Ioc]
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
        simpa only [W, H, K, D, mul_assoc] using
          essSup_position_weighted_spatialDuhamelDifference_le solution hC hc source h hs ht
            (hlower t ht) (hdecay s ⟨hs.1.le, hs.2⟩) v
      _ = _ := lintegral_const_mul' K _ hK
  have hinit : ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight (eta 0) (x - t • v, v) *
        ENNReal.ofReal |spatialDensityIncrement initial h (x - t • v) v| ≤ Dzero := by
    have hi : ∀ᵐ y : Boltzmann.Position d ∂volume,
        maxwellianWeight (eta 0) (y, v) * ENNReal.ofReal |spatialDensityIncrement initial h y v| ≤ Dzero :=
      (ENNReal.ae_le_essSup _).mono (fun _ hy => hy.trans (le_iSup
        (fun u : Boltzmann.Velocity d => essSup (fun y : Boltzmann.Position d =>
          maxwellianWeight (eta 0) (y, u) * ENNReal.ofReal |spatialDensityIncrement initial h y u|) volume) v))
    simpa only [← sub_eq_add_neg] using (measurePreserving_add_right
      (volume : Measure (Boltzmann.Position d)) (-(t • v))).quasiMeasurePreserving.ae hi
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [forall_velocity_ae_position_spatialIncrement_duhamel solution hd hb hfixed h t ht v,
    hinit, ENNReal.ae_le_essSup J] with x hx hi hj
  rw [hx]
  calc
    _ ≤ W x * (ENNReal.ofReal |spatialDensityIncrement initial h (x - t • v) v| +
        ENNReal.ofReal |∫ s in (0 : ℝ)..t, H (s, x)|) := by
      apply mul_le_mul' le_rfl
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ ≤ Dzero + essSup J volume := by
      rw [mul_add]
      apply add_le_add _ hj
      exact (mul_le_mul' (maxwellianWeight_mono_beta hweight0 (x, v)) le_rfl).trans hi
    _ ≤ _ := add_le_add le_rfl hJ

/-- The same original all-velocity increment comparison in real form.
Actual preliminary finiteness and genuine half-singular time L1 are proved
before either extended-to-real conversion, with no desired modulus premise. -/
theorem FiniteIntervalClassicalBoltzmannSolution.iSup_essSup_position_spatialDensityIncrement_toReal_volterra_of_forall_velocity_ae_bound
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hlower : ∀ s ∈ paperSolutionTimeInterval T, b ≤ eta s)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, maxwellianWeight (eta s) (x, v) * f s (x, v) ≤ C)
    (h : Boltzmann.Position d) (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T)
    (hdecay : ∀ s ∈ Ico 0 t, eta t - eta s ≤ -(c * (t - s))) :
    (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
      maxwellianWeight (eta t) (x, v) * ENNReal.ofReal |spatialDensityIncrement (f t) h x v|) volume).toReal ≤
      (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
        maxwellianWeight (eta 0) (x, v) * ENNReal.ofReal |spatialDensityIncrement initial h x v|) volume).toReal +
      (collisionIncrementGaussianCoefficient b C.toReal c d).toReal *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) *
          (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
            maxwellianWeight (eta s) (x, v) * ENNReal.ofReal |spatialDensityIncrement (f s) h x v|) volume).toReal := by
  let D (s : ℝ) := ⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
    maxwellianWeight (eta s) (x, v) * ENNReal.ofReal |spatialDensityIncrement (f s) h x v|) volume
  let Dzero := ⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
    maxwellianWeight (eta 0) (x, v) * ENNReal.ofReal |spatialDensityIncrement initial h x v|) volume
  let K := collisionIncrementGaussianCoefficient b C.toReal c d
  let B (s : ℝ) := (t - s) ^ (-1 / 2 : ℝ) * (D s).toReal
  have hK : K ≠ ⊤ := collisionIncrementGaussianCoefficient_ne_top hb C.toReal c
  have hD (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : D s ≠ ⊤ :=
    (iSup_essSup_position_spatialDensityIncrement_finite_real_bounds_of_forall_velocity_ae_bound
      hC (source s hs) h).2.1
  have hzero : (0 : ℝ) ∈ paperSolutionTimeInterval T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hDzero : Dzero ≠ ⊤ := by
    simpa only [D, Dzero, solution.equation.initial_eq] using hD 0 hzero
  have hB : IntervalIntegrable B volume 0 t :=
    solution.intervalIntegrable_halfSingularKernel_iSup_essSup_position_spatialDensityIncrement_of_forall_velocity_ae_bound
      eta heta hC source h ht
  have hBnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] B := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) ENNReal.toReal_nonneg
  have hIntnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, B s := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_nonneg_of_ae hBnonneg
  have hconversion : (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * D s) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, B s) := by
    calc
      _ = ∫⁻ s in Ioc 0 t, ENNReal.ofReal (B s) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
        dsimp only [B]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _),
          ENNReal.ofReal_toReal (hD s ⟨hs.1.le, hs.2.trans ht.2⟩)]
      _ = _ := by
        rw [intervalIntegral.integral_of_le ht.1]
        exact (ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hB) hBnonneg).symm
  have hbound : D t ≤ Dzero + K * ∫⁻ s in Ioc 0 t,
      ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * D s :=
    solution.iSup_essSup_position_spatialDensityIncrement_volterra_of_forall_velocity_ae_bound
      hd hb hc eta hlower hC source h t ht hdecay
  rw [hconversion] at hbound
  have hproduct : K * ENNReal.ofReal (∫ s in (0 : ℝ)..t, B s) ≠ ⊤ :=
    ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hDzero, hproduct⟩) hbound
  rw [ENNReal.toReal_add hDzero hproduct, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hIntnonneg] at hreal
  exact hreal

end

end Boltzmann.Kinetic
