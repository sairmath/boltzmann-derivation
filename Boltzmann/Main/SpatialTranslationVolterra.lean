module

public import Boltzmann.Estimates.CollisionSpatialIncrementWeightedBound
public import Boltzmann.Estimates.SpatialTranslationDuhamel
public import Boltzmann.Main.SpatialTranslationTimeKernel
public import Boltzmann.Estimates.InitialSpatialTranslationBound
public import Boltzmann.Estimates.IntegralEssSup

/-!
# Actual-source spatial translation comparison on the physical time interval

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original solution, fixed source bound at twice beta, and
explicit decreasing weight give the genuine characteristic collision
translation estimate. The scalar size is the essential supremum of the
actual weighted real density increment, not the ordinary Bol norm.

All positive-gap assumptions are derived from the stated integration and
target times. Physical collision certificates are those of the actual
solution. Phase exceptional sets may depend on both times and the fixed
spatial shift. No evolved spatial or velocity regularity is supplied.

The final theorem derives the actual phase-essential spatial-translation
Volterra inequality. Joint measurability justifies the one-sided essential
supremum/integral comparison; source-derived scalar integrability justifies
the lossless real integral conversion. The unchanged joint initial gradient
bound supplies the initial translation modulus under its explicit lattice
cover. This does not upgrade the original density representative to spatial
continuity, prove ordinary Bol-norm propagation, or assert all of (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {beta T A : ℝ} {f : TimeDependentDensity d}
  {initial : NonnegativePhaseDensity d}

/-- The actual-source schedule and genuine characteristic shear give the
weighted spatial Duhamel difference bound for each strictly earlier time.
No ordinary norm, covering, increment-finiteness or regularity is assumed. -/
theorem theoremOneClassical_ae_weighted_spatialDuhamelDifference_le
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hbeta : 0 < beta) (hT : 0 ≤ T) (bound : maxwellianEssSupBound beta A f T)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (htT : t ≤ T)
    (h : Boltzmann.Position d) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
        ENNReal.ofReal |intervalDuhamelIntegrand T f solution.equation.collision_finite
            t (z.1 + h, z.2) s -
          intervalDuhamelIntegrand T f solution.equation.collision_finite t z s| ≤
        collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d *
          ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) *
            essSup (fun q : Boltzmann.PhasePoint d ↦
              maxwellianWeight (theoremOneDecreasingWeight beta T s) q *
                ENNReal.ofReal |spatialDensityIncrement (f s) h q.1 q.2|) volume := by
  have hs : s ∈ Icc 0 T := ⟨hs0, hst.le.trans htT⟩
  have ht : t ∈ Icc 0 T := ⟨hs0.trans hst.le, htT⟩
  have hp := theoremOneDecreasingWeight_properties hbeta hT
  have hr : 0 < t - s := sub_pos.mpr hst
  have hdecay : theoremOneDecreasingWeight beta T t - theoremOneDecreasingWeight beta T s ≤
      -((beta / (T + 1)) * (t - s)) := by
    rw [hp.2.2.2.2 s t]
    exact le_of_eq (by ring)
  have hstatic := ae_maxwellianWeight_mul_abs_collisionOperator_spatial_sub_le_of_essSup
    (hp.2.2.1 t ht).1 hp.1 hr hdecay (solution.measurable_on_interval s hs)
    (theoremOneDecreasingWeight_essSup hbeta hT bound hs) h (le_refl _)
  have hshifted := (measurePreserving_freeTransport (d := d) (-(t - s))).quasiMeasurePreserving.ae
    hstatic
  simp only [freeTransport, neg_smul, ← sub_eq_add_neg] at hshifted
  filter_upwards [hshifted] with z hz
  rw [intervalDuhamelIntegrand_spatial_sub_eq_collisionOperator
    T f solution.equation.collision_finite t z h s hs]
  have hbound := hz
    (solution.equation.collision_finite s hs (z.1 - (t - s) • z.2, z.2))
    (solution.equation.collision_finite s hs (z.1 - (t - s) • z.2 + h, z.2))
  calc
    _ ≤ collisionLocalizationMass beta d *
        ENNReal.ofReal (2 / Real.sqrt ((beta / (T + 1)) * (t - s))) *
          (4 * ENNReal.ofReal A *
            essSup (fun q : Boltzmann.PhasePoint d ↦
              maxwellianWeight (theoremOneDecreasingWeight beta T s) q *
                ENNReal.ofReal |spatialDensityIncrement (f s) h q.1 q.2|) volume) := hbound
    _ = (4 * collisionLocalizationMass beta d * ENNReal.ofReal A *
        ENNReal.ofReal (2 / Real.sqrt ((beta / (T + 1)) * (t - s)))) *
          essSup (fun q : Boltzmann.PhasePoint d ↦
            maxwellianWeight (theoremOneDecreasingWeight beta T s) q *
              ENNReal.ofReal |spatialDensityIncrement (f s) h q.1 q.2|) volume := by ring
    _ = _ := by
      rw [collisionIncrementGaussianCoefficient_mul_time_rpow beta A hp.1.le hr]
      norm_num

/-- The same actual source estimate in real form, after deriving finiteness
of the coefficient and actual essential increment from the source hypotheses. -/
theorem theoremOneClassical_ae_real_weighted_spatialDuhamelDifference_le
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hbeta : 0 < beta) (hT : 0 ≤ T) (bound : maxwellianEssSupBound beta A f T)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (htT : t ≤ T)
    (h : Boltzmann.Position d) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      Real.exp (theoremOneDecreasingWeight beta T t * ‖z.2‖ ^ 2) *
        |intervalDuhamelIntegrand T f solution.equation.collision_finite t (z.1 + h, z.2) s -
          intervalDuhamelIntegrand T f solution.equation.collision_finite t z s| ≤
        (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
          (t - s) ^ (-1 / 2 : ℝ) *
            (essSup (fun q : Boltzmann.PhasePoint d ↦
              maxwellianWeight (theoremOneDecreasingWeight beta T s) q *
                ENNReal.ofReal |spatialDensityIncrement (f s) h q.1 q.2|) volume).toReal := by
  have hs : s ∈ Icc 0 T := ⟨hs0, hst.le.trans htT⟩
  have hD := (theoremOneDecreasingWeight_spatialDensityIncrement_finite_real_bounds
    hbeta hT bound hs h).1
  have hC := collisionIncrementGaussianCoefficient_ne_top (d := d) hbeta A (beta / (T + 1))
  filter_upwards [theoremOneClassical_ae_weighted_spatialDuhamelDifference_le
    solution hbeta hT bound hs0 hst htT h] with z hz
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hD) hz
  simpa only [ENNReal.toReal_mul, maxwellianWeight,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_pos.mpr hst).le _)] using hr

private theorem essSup_weighted_spatialDuhamelIntegral_le
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hbeta : 0 < beta) (hT : 0 ≤ T) (bound : maxwellianEssSupBound beta A f T)
    (h : Boltzmann.Position d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
        ENNReal.ofReal |∫ s in (0 : ℝ)..t,
          intervalDuhamelIntegrand T f solution.equation.collision_finite t (z.1 + h, z.2) s -
            intervalDuhamelIntegrand T f solution.equation.collision_finite t z s|) volume ≤
      ENNReal.ofReal ((collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) *
          (essSup (fun q : Boltzmann.PhasePoint d ↦
            maxwellianWeight (theoremOneDecreasingWeight beta T s) q *
              ENNReal.ofReal |spatialDensityIncrement (f s) h q.1 q.2|) volume).toReal) := by
  let C := collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d
  let D : ℝ → ℝ≥0∞ := fun s ↦ essSup (fun q : Boltzmann.PhasePoint d ↦
    maxwellianWeight (theoremOneDecreasingWeight beta T s) q *
      ENNReal.ofReal |spatialDensityIncrement (f s) h q.1 q.2|) volume
  let B : ℝ → ℝ := fun s ↦ (t - s) ^ (-1 / 2 : ℝ) * (D s).toReal
  let W : Boltzmann.PhasePoint d → ℝ≥0∞ :=
    fun z ↦ maxwellianWeight (theoremOneDecreasingWeight beta T t) z
  let H : ℝ × Boltzmann.PhasePoint d → ℝ := fun p ↦
    intervalDuhamelIntegrand T f solution.equation.collision_finite t (p.2.1 + h, p.2.2) p.1 -
      intervalDuhamelIntegrand T f solution.equation.collision_finite t p.2 p.1
  have hC : C ≠ ⊤ := collisionIncrementGaussianCoefficient_ne_top hbeta A (beta / (T + 1))
  have hD (s : ℝ) (hs : s ∈ Icc 0 T) : D s ≠ ⊤ :=
    (theoremOneDecreasingWeight_spatialDensityIncrement_finite_real_bounds
      hbeta hT bound hs h).1
  have hH : Measurable H := by
    have hshift : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
        (p.1, (p.2.1 + h, p.2.2))) := by fun_prop
    exact ((solution.measurable_jointIntervalDuhamelIntegrand t).comp hshift).sub
      (solution.measurable_jointIntervalDuhamelIntegrand t)
  have hW : Measurable W := by unfold W maxwellianWeight; fun_prop
  have hintegral := essSup_weighted_abs_integral_le_lintegral_essSup
    (volume.restrict (Ioc 0 t)) (volume : Measure (Boltzmann.PhasePoint d))
    hH hW (fun _ ↦ ENNReal.ofReal_ne_top)
  have hB : IntervalIntegrable B volume 0 t :=
    theoremOneClassical_intervalIntegrable_halfSingularKernel_spatialDensityIncrement
      solution hbeta hT bound h ht
  have hBnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) ENNReal.toReal_nonneg
  have hconversion : (∫⁻ s in Ioc 0 t, ENNReal.ofReal (B s)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, B s) := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hB) hBnonneg).symm
  calc
    _ ≤ ∫⁻ s in Ioc 0 t,
        essSup (fun z : Boltzmann.PhasePoint d ↦ W z * ENNReal.ofReal |H (s, z)|) volume := by
      simpa only [W, H, intervalIntegral.integral_of_le ht.1] using hintegral
    _ ≤ ∫⁻ s in Ioc 0 t, C * (ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * D s) := by
      apply lintegral_mono_ae
      rw [← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hpoint := essSup_le_of_ae_le _
        (theoremOneClassical_ae_weighted_spatialDuhamelDifference_le
          solution hbeta hT bound hs.1.le hs.2 ht.2 h)
      simpa only [W, H, C, D, mul_assoc] using hpoint
    _ = C * ∫⁻ s in Ioc 0 t, ENNReal.ofReal (B s) := by
      rw [lintegral_const_mul' C _ hC]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp only [B]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _),
        ENNReal.ofReal_toReal (hD s ⟨hs.1.le, hs.2.trans ht.2⟩)]
    _ = ENNReal.ofReal (C.toReal * ∫ s in (0 : ℝ)..t, B s) := by
      rw [hconversion, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
    _ = _ := rfl

/-- The unchanged initial spatial-gradient hypothesis and actual Duhamel
equation yield the spatial-translation singular Volterra inequality. The
quantity is the actual phase essential supremum, with finite real conversion.
Both zero target time and a zero-length source interval are included. -/
theorem theoremOneClassical_spatialDensityIncrement_essSup_toReal_volterra
    {B₀ : ℝ} (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (h : Boltzmann.Position d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
        ENNReal.ofReal |spatialDensityIncrement (f t) h z.1 z.2|) volume).toReal ≤
      max B₀ 0 * ‖h‖ +
        (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
          ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) *
            (essSup (fun q : Boltzmann.PhasePoint d ↦
              maxwellianWeight (theoremOneDecreasingWeight beta T s) q *
                ENNReal.ofReal |spatialDensityIncrement (f s) h q.1 q.2|) volume).toReal := by
  let C := collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d
  let D : ℝ → ℝ≥0∞ := fun s ↦ essSup (fun q : Boltzmann.PhasePoint d ↦
    maxwellianWeight (theoremOneDecreasingWeight beta T s) q *
      ENNReal.ofReal |spatialDensityIncrement (f s) h q.1 q.2|) volume
  let R : ℝ := C.toReal * ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * (D s).toReal
  let G : Boltzmann.PhasePoint d → ℝ≥0∞ := fun z ↦
    maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
      ENNReal.ofReal |∫ s in (0 : ℝ)..t,
        intervalDuhamelIntegrand T f solution.equation.collision_finite t (z.1 + h, z.2) s -
          intervalDuhamelIntegrand T f solution.equation.collision_finite t z s|
  have hRnonneg : 0 ≤ R := by
    apply mul_nonneg ENNReal.toReal_nonneg
    apply intervalIntegral.integral_nonneg ht.1
    intro s hs
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) ENNReal.toReal_nonneg
  have hG : essSup G volume ≤ ENNReal.ofReal R :=
    essSup_weighted_spatialDuhamelIntegral_le solution hbeta hT bound h ht
  have hinitial (z : Boltzmann.PhasePoint d) :
      maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
        ENNReal.ofReal |spatialDensityIncrement f₀ h (z.1 - t • z.2) z.2| ≤
          ENNReal.ofReal (max B₀ 0 * ‖h‖) := by
    have hi := regularity.bolIntegrand_spatial_translation_le hcover h (z.1 - t • z.2, z.2)
    have hw := maxwellianWeight_mono_beta
      ((theoremOneDecreasingWeight_properties hbeta hT).2.2.1 t ht).2
      (z.1 - t • z.2, z.2)
    have hb := (mul_le_mul' hw (le_refl (ENNReal.ofReal
      |spatialDensityIncrement f₀ h (z.1 - t • z.2) z.2|))).trans hi
    simpa only [maxwellianWeight, ENNReal.ofReal_mul (le_max_right B₀ 0), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_zero] using hb
  have hduhamel := solution.ae_spatialDensityIncrement_duhamel_of_essSup
    (show 0 < 2 * beta by positivity) bound t ht h
  have hbound : D t ≤ ENNReal.ofReal (max B₀ 0 * ‖h‖ + R) := by
    apply essSup_le_of_ae_le _
    filter_upwards [hduhamel, ENNReal.ae_le_essSup G] with z hz hgz
    rw [hz]
    calc
      _ ≤ maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
          (ENNReal.ofReal |spatialDensityIncrement f₀ h (z.1 - t • z.2) z.2| +
            ENNReal.ofReal |∫ s in (0 : ℝ)..t,
              intervalDuhamelIntegrand T f solution.equation.collision_finite t (z.1 + h, z.2) s -
                intervalDuhamelIntegrand T f solution.equation.collision_finite t z s|) := by
        apply mul_le_mul' le_rfl
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ ≤ ENNReal.ofReal (max B₀ 0 * ‖h‖) + ENNReal.ofReal R := by
        rw [mul_add]
        exact add_le_add (hinitial z) (hgz.trans hG)
      _ = _ := (ENNReal.ofReal_add (mul_nonneg (le_max_right B₀ 0) (norm_nonneg _)) hRnonneg).symm
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  simpa only [ENNReal.toReal_ofReal (add_nonneg
    (mul_nonneg (le_max_right B₀ 0) (norm_nonneg _)) hRnonneg)] using hr

end

end Boltzmann.Main
