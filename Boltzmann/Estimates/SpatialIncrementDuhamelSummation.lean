module

public import Boltzmann.Estimates.LocalizedSpatialIncrementDuhamel
public import Boltzmann.Estimates.SpatialIncrementNormTimeMeasurable
public import Boltzmann.Estimates.CollisionLocalizationCoefficient

/-!
# Genuine unweighted Bol-norm spatial-increment Volterra comparison

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual Duhamel/localization chain and lattice summation after
(A.10), applied to the actual spatial translation increment.

The same specified density and literal increment are retained. The proved
local comparison is summed over the original unweighted integer lattice.
The nearby radius is exactly 2^n+2, and the existing genuine multiplicity
and Gaussian dyadic count give the stated coefficient with four times one
background amplitude and the full collision sphere mass.

Each actual local increment cell is time lower semicontinuous from the
specified density's spatial and characteristic continuities. Hence its
countable dyadic majorant is genuinely measurable on the closed-time
subtype, and then on the actual restricted integration interval BEFORE
the lattice-sum/time-lintegral interchange. No scalar-majorant or
uncountable-local-supremum measurability is inserted as a premise.

The positive-gap summation is used only on Ioo 0 t and transferred to
Ioc 0 t by genuine equality of restricted measures. The free term remains
the transport of the ACTUAL initial increment. The weight eta is unchanged,
and all norms may be infinite. No finite evolving norm, desired evolution
inequality, Gronwall estimate, gradient Bol bound or complete (A.5) is
assumed or concluded. The zero-target and singleton cases are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The exact unweighted spatial-increment collision coefficient after
partner, full sphere and genuine dyadic lattice summation. -/
def spatialIncrementBolCollisionCoefficient (betaBase c T : ℝ)
    (C : ℝ≥0∞) (d : ℕ) : ℝ≥0∞ :=
  4 * collisionLocalizationMass betaBase d * C *
    ENNReal.ofReal ((2 / Real.sqrt c) * Real.exp (c / (8 * T))) *
      dyadicBolLocalizationCoefficient (c / (8 * T)) d

/-- Finiteness depends only on genuine finite numerical/background inputs,
not on any finite norm or evolution estimate for the increment. -/
theorem spatialIncrementBolCollisionCoefficient_ne_top
    {d : ℕ} {betaBase c T : ℝ} {C : ℝ≥0∞}
    (hbase : 0 < betaBase) (hc : 0 < c) (hT : 0 < T) (hC : C ≠ ⊤) :
    spatialIncrementBolCollisionCoefficient betaBase c T C d ≠ ⊤ := by
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) (collisionLocalizationMass_ne_top hbase)) hC)
      ENNReal.ofReal_ne_top)
    (dyadicBolLocalizationCoefficient_ne_top (div_pos hc (by positivity)) d)

/-- Sum the actual dyadic nearby increment cells with the genuine
multiplicity bound. The norm may be infinite and no cover is required
for this purely summational step. -/
theorem tsum_spatialIncrementDuhamelDyadicMajorant_le
    {d : ℕ} {c s t : ℝ} (hc : 0 ≤ c) (hst : s < t)
    (eta : ℝ → ℝ) (q : TimeDependentDensity d) (betaBase T : ℝ)
    (C : ℝ≥0∞) (h : Boltzmann.Position d) :
    (∑' k : Fin d → ℤ, spatialIncrementDuhamelDyadicMajorant eta q betaBase c T t C h k s) ≤
      spatialIncrementBolCollisionCoefficient betaBase c T C d *
        ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
          bolNorm (eta s) (fun z : Boltzmann.PhasePoint d ↦
            ENNReal.ofReal |spatialDensityIncrement (q s) h z.1 z.2|) := by
  let delta : NonnegativePhaseDensity d := fun z ↦
    ENNReal.ofReal |spatialDensityIncrement (q s) h z.1 z.2|
  let W : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2))
  have hsum :
      (∑' k : Fin d → ℤ, ∑' n : ℕ, W n *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup (eta s) delta j.1) ≤
        dyadicBolLocalizationCoefficient (c / (8 * T)) d * bolNorm (eta s) delta := by
    rw [ENNReal.tsum_comm]
    simp_rw [← ENNReal.tsum_mul_left]
    exact tsum_dyadic_neighborhood_bolLocalSup_le (c / (8 * T)) (eta s) delta
  let P : ℝ≥0∞ := 4 * collisionLocalizationMass betaBase d * C *
    ENNReal.ofReal ((2 / Real.sqrt (c * (t - s))) * Real.exp (c / (8 * T)))
  calc
    _ = P * (∑' k : Fin d → ℤ, ∑' n : ℕ, W n *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup (eta s) delta j.1) := ENNReal.tsum_mul_left
    _ ≤ P * (dyadicBolLocalizationCoefficient (c / (8 * T)) d * bolNorm (eta s) delta) :=
      mul_le_mul' le_rfl hsum
    _ = _ := by
      dsimp only [P, delta, spatialIncrementBolCollisionCoefficient]
      rw [collisionLocalization_timeFactor_eq_rpow hc (sub_pos.mpr hst) T,
        ENNReal.ofReal_mul (by positivity)]
      ring

private theorem measurable_spatialIncrementDuhamelDyadicMajorant_on_interval
    {d : ℕ} {T : ℝ} {eta : ℝ → ℝ} {q : TimeDependentDensity d}
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (q s (x, v)).toReal))
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (betaBase c t : ℝ) (C : ℝ≥0∞) (h : Boltzmann.Position d) (k : Fin d → ℤ) :
    Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      spatialIncrementDuhamelDyadicMajorant eta q betaBase c T t C h k s.1) := by
  have hsum : Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup (eta s.1) (fun z : Boltzmann.PhasePoint d ↦
            ENNReal.ofReal |spatialDensityIncrement (q s.1) h z.1 z.2|) j.1) := by
    apply Measurable.tsum
    intro n
    apply measurable_const.mul
    exact Measurable.tsum fun j ↦
      (lowerSemicontinuous_bolLocalSup_spatialDensityIncrement_on_interval
        heta hspatial hchar h j.1).measurable
  have htime : Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      ENNReal.ofReal ((2 / Real.sqrt (c * (t - s.1))) * Real.exp (c / (8 * T)))) := by
    fun_prop
  exact (measurable_const.mul htime).mul hsum

end

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Genuine unweighted Bol-norm Volterra comparison for the SAME actual
spatial increment. Local time measurability is proved before Tonelli; no
finite norm or desired evolution comparison is assumed. -/
theorem IntervalMildBoltzmannSolution.bolNorm_spatialDensityIncrement_volterra
    {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d} {q : TimeDependentDensity d}
    (solution : IntervalMildBoltzmannSolution T initial q)
    {eta : ℝ → ℝ} {betaBase c : ℝ} {C : ℝ≥0∞}
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (q s (x, v)).toReal))
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (hcover : LatticeBallsCover d) (hc : 0 < c)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      q s z ≤ C * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)))
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (hbase : betaBase ≤ eta t)
    (hdecay : ∀ s ∈ Ioo 0 t, eta t - eta s ≤ -(c * (t - s))) (h : Boltzmann.Position d) :
    bolNorm (eta t) (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal |spatialDensityIncrement (q t) h z.1 z.2|) ≤
      bolNorm (eta t) (transportDensity t (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal |spatialDensityIncrement initial h z.1 z.2|)) +
      ∫⁻ s in Ioc 0 t, spatialIncrementBolCollisionCoefficient betaBase c T C d *
        ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
          bolNorm (eta s) (fun z : Boltzmann.PhasePoint d ↦
            ENNReal.ofReal |spatialDensityIncrement (q s) h z.1 z.2|) := by
  have hm (k : Fin d → ℤ) : AEMeasurable
      (spatialIncrementDuhamelDyadicMajorant eta q betaBase c T t C h k)
      (volume.restrict (Ioc 0 t)) := by
    have hfull : AEMeasurable
        (spatialIncrementDuhamelDyadicMajorant eta q betaBase c T t C h k)
        (volume.restrict (paperSolutionTimeInterval T)) :=
      aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
        (measurable_spatialIncrementDuhamelDyadicMajorant_on_interval
          heta hspatial hchar betaBase c t C h k)
    exact hfull.mono_measure (Measure.restrict_mono
      (fun s hs ↦ (show s ∈ paperSolutionTimeInterval T from ⟨hs.1.le, hs.2.trans ht.2⟩)) le_rfl)
  have hintegral :
      (∑' k : Fin d → ℤ, ∫⁻ s in Ioc 0 t,
        spatialIncrementDuhamelDyadicMajorant eta q betaBase c T t C h k s) ≤
        ∫⁻ s in Ioc 0 t, spatialIncrementBolCollisionCoefficient betaBase c T C d *
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
            bolNorm (eta s) (fun z : Boltzmann.PhasePoint d ↦
              ENNReal.ofReal |spatialDensityIncrement (q s) h z.1 z.2|) := by
    rw [← lintegral_tsum hm]
    apply lintegral_mono_ae
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    exact tsum_spatialIncrementDuhamelDyadicMajorant_le hc.le hs.2 eta q betaBase T C h
  calc
    _ ≤ ∑' k : Fin d → ℤ,
        (bolLocalSup (eta t) (transportDensity t (fun z : Boltzmann.PhasePoint d ↦
          ENNReal.ofReal |spatialDensityIncrement initial h z.1 z.2|)) k +
          ∫⁻ s in Ioc 0 t, spatialIncrementDuhamelDyadicMajorant eta q betaBase c T t C h k s) :=
      ENNReal.tsum_le_tsum fun k ↦ solution.bolLocalSup_spatialDensityIncrement_le_dyadic
        hq hcover hc source t ht hbase hdecay h k
    _ = bolNorm (eta t) (transportDensity t (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal |spatialDensityIncrement initial h z.1 z.2|)) +
        ∑' k : Fin d → ℤ, ∫⁻ s in Ioc 0 t,
          spatialIncrementDuhamelDyadicMajorant eta q betaBase c T t C h k s := ENNReal.tsum_add
    _ ≤ _ := add_le_add le_rfl hintegral

end

end Boltzmann.Kinetic
