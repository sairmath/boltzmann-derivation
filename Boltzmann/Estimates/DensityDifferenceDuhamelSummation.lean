module

public import Boltzmann.Estimates.DensityDifferenceDuhamel
public import Boltzmann.Estimates.DensityDifferenceNormPreliminary
public import Boltzmann.Estimates.SpatialIncrementDuhamelSummation

/-!
# Actual two-density unweighted Bol-norm Volterra comparison

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the physical quadratic equation and Duhamel/localization
chain (A.6)--(A.10). Both specified densities and the ACTUAL initial
difference are retained. Actual local time lower semicontinuity yields
the countable majorant measurability BEFORE Tonelli. Exact dyadic lattice
multiplicity and full sphere give the same four-term coefficient.
The positive gap is used only off the null diagonal. All extended norms
may be infinite; there is no desired finite comparison or evolution
premise, change of original cells, or silent weight loss.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Sum the actual dyadic nearby difference cells with the genuine
multiplicity bound. The norm may be infinite and no cover is required
for this purely summational step. -/
theorem tsum_densityDifferenceDuhamelDyadicMajorant_le
    {d : ℕ} {c s t : ℝ} (hc : 0 ≤ c) (hst : s < t)
    (eta : ℝ → ℝ) (f g : TimeDependentDensity d) (betaBase T : ℝ)
    (C : ℝ≥0∞) :
    (∑' k : Fin d → ℤ, densityDifferenceDuhamelDyadicMajorant eta f g betaBase c T t C k s) ≤
      spatialIncrementBolCollisionCoefficient betaBase c T C d *
        ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
          bolNorm (eta s) (fun z : Boltzmann.PhasePoint d ↦
            ENNReal.ofReal |(f s z).toReal - (g s z).toReal|) := by
  let delta : NonnegativePhaseDensity d := fun z ↦
    ENNReal.ofReal |(f s z).toReal - (g s z).toReal|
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

private theorem measurable_densityDifferenceDuhamelDyadicMajorant_on_interval
    {d : ℕ} {T : ℝ} {eta : ℝ → ℝ} {f g : TimeDependentDensity d}
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hfSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (f s (x, v)).toReal))
    (hgSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (g s (x, v)).toReal))
    (hfChar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (hgChar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (g s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (betaBase c t : ℝ) (C : ℝ≥0∞) (k : Fin d → ℤ) :
    Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      densityDifferenceDuhamelDyadicMajorant eta f g betaBase c T t C k s.1) := by
  have hsum : Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup (eta s.1) (fun z : Boltzmann.PhasePoint d ↦
            ENNReal.ofReal |(f s.1 z).toReal - (g s.1 z).toReal|) j.1) := by
    apply Measurable.tsum
    intro n
    apply measurable_const.mul
    exact Measurable.tsum fun j ↦
      (lowerSemicontinuous_bolLocalSup_densityDifference_on_interval
        heta hfSpatial hgSpatial hfChar hgChar j.1).measurable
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

/-- Genuine unweighted Bol-norm Volterra comparison for the two specified densities'
actual difference. Local time measurability is proved before Tonelli; no
finite norm or desired evolution comparison is assumed. -/
theorem IntervalMildBoltzmannSolution.bolNorm_densityDifference_volterra
    {d : ℕ} {T : ℝ} {initialF initialG : NonnegativePhaseDensity d} {f g : TimeDependentDensity d}
    (solutionF : IntervalMildBoltzmannSolution T initialF f)
    (solutionG : IntervalMildBoltzmannSolution T initialG g)
    {eta : ℝ → ℝ} {betaBase c : ℝ} {C : ℝ≥0∞}
    (hf : ∀ s ∈ paperSolutionTimeInterval T, Measurable (f s))
    (hg : ∀ s ∈ paperSolutionTimeInterval T, Measurable (g s))
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hfSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (f s (x, v)).toReal))
    (hgSpatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (g s (x, v)).toReal))
    (hfChar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (hgChar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (g s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (hcover : LatticeBallsCover d) (hc : 0 < c)
    (sourceF : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ C * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)))
    (sourceG : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      g s z ≤ C * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)))
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (hbase : betaBase ≤ eta t)
    (hdecay : ∀ s ∈ Ioo 0 t, eta t - eta s ≤ -(c * (t - s))) :
    bolNorm (eta t) (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal |(f t z).toReal - (g t z).toReal|) ≤
      bolNorm (eta t) (transportDensity t (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal |(initialF z).toReal - (initialG z).toReal|)) +
      ∫⁻ s in Ioc 0 t, spatialIncrementBolCollisionCoefficient betaBase c T C d *
        ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
          bolNorm (eta s) (fun z : Boltzmann.PhasePoint d ↦
            ENNReal.ofReal |(f s z).toReal - (g s z).toReal|) := by
  have hm (k : Fin d → ℤ) : AEMeasurable
      (densityDifferenceDuhamelDyadicMajorant eta f g betaBase c T t C k)
      (volume.restrict (Ioc 0 t)) := by
    have hfull : AEMeasurable
        (densityDifferenceDuhamelDyadicMajorant eta f g betaBase c T t C k)
        (volume.restrict (paperSolutionTimeInterval T)) :=
      aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
        (measurable_densityDifferenceDuhamelDyadicMajorant_on_interval
          heta hfSpatial hgSpatial hfChar hgChar betaBase c t C k)
    exact hfull.mono_measure (Measure.restrict_mono
      (fun s hs ↦ (show s ∈ paperSolutionTimeInterval T from ⟨hs.1.le, hs.2.trans ht.2⟩)) le_rfl)
  have hintegral :
      (∑' k : Fin d → ℤ, ∫⁻ s in Ioc 0 t,
        densityDifferenceDuhamelDyadicMajorant eta f g betaBase c T t C k s) ≤
        ∫⁻ s in Ioc 0 t, spatialIncrementBolCollisionCoefficient betaBase c T C d *
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
            bolNorm (eta s) (fun z : Boltzmann.PhasePoint d ↦
              ENNReal.ofReal |(f s z).toReal - (g s z).toReal|) := by
    rw [← lintegral_tsum hm]
    apply lintegral_mono_ae
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    exact tsum_densityDifferenceDuhamelDyadicMajorant_le hc.le hs.2 eta f g betaBase T C
  calc
    _ ≤ ∑' k : Fin d → ℤ,
        (bolLocalSup (eta t) (transportDensity t (fun z : Boltzmann.PhasePoint d ↦
          ENNReal.ofReal |(initialF z).toReal - (initialG z).toReal|)) k +
          ∫⁻ s in Ioc 0 t, densityDifferenceDuhamelDyadicMajorant eta f g betaBase c T t C k s) :=
      ENNReal.tsum_le_tsum fun k ↦ solutionF.bolLocalSup_densityDifference_le_dyadic solutionG
        hf hg hcover hc sourceF sourceG t ht hbase hdecay k
    _ = bolNorm (eta t) (transportDensity t (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal |(initialF z).toReal - (initialG z).toReal|)) +
        ∑' k : Fin d → ℤ, ∫⁻ s in Ioc 0 t,
          densityDifferenceDuhamelDyadicMajorant eta f g betaBase c T t C k s := ENNReal.tsum_add
    _ ≤ _ := add_le_add le_rfl hintegral

end

end Boltzmann.Kinetic
