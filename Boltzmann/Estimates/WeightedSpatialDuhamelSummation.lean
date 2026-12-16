module

public import Boltzmann.Estimates.SpatialEssentialDuhamelDyadic
public import Boltzmann.Estimates.WeightedSpatialEssentialCollision

/-!
# Genuine weighted lattice and time summation of local Duhamel bounds

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual lattice summation after (A.10). The existing weighted
dyadic convolution is applied to the literal every-velocity spatial-essential
density cells, without assuming any cell or lattice sum finite. The exact
collision time coefficient is normalized to the inverse-half-power kernel.

For the original finite interval-classical solution, each genuine dyadic
density majorant is time measurable on the physical closed-time subtype.
Restriction to (0,t] is proved before the weighted lattice/time Tonelli
identity is used. Only finite exponential lattice weights are extracted.
The strict-gap summation bound is used on (0,t), and the excluded endpoint
is removed by the actual equality of restricted measures.

Finally the actual local Duhamel comparisons are summed. No measurability
of an uncountable collision-cell supremum, finite ordinary or auxiliary norm,
desired evolution inequality, all-position equation, or ordinary-supremum
identification is assumed. All displayed comparisons remain extended and
retain zero elapsed time, including the singleton physical interval.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Pure weighted summation of the ACTUAL dyadic density-cell majorant.
The positive geometric time horizon is explicit; density cells may be
infinite, and the coefficient is uniform for lattice scales in [0,1]. -/
theorem tsum_weighted_spatialEssentialDuhamelDyadicMajorant_le
    {d : ℕ} {c T s t lambda : ℝ} (hc : 0 < c) (hT : 0 < T) (hst : s < t)
    (hlambda : 0 ≤ lambda) (hlambdaone : lambda ≤ 1)
    (eta : ℝ → ℝ) (f : TimeDependentDensity d) (betaBase A : ℝ) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k s) ≤
      weightedSpatialCollisionCoefficient betaBase A c T d *
        ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
          ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
            ⨆ v : Boltzmann.Velocity d, essSup
              (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s) (f s) (x, v))
              (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  let L (k : Fin d → ℤ) : ℝ≥0∞ := ⨆ v : Boltzmann.Velocity d, essSup
    (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s) (f s) (x, v))
    (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
  let W (n : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2))
  let a (k : Fin d → ℤ) : ℝ≥0∞ := ENNReal.ofReal (latticeExponentialWeight lambda k)
  let C : ℝ≥0∞ := 2 * collisionLocalizationMass betaBase d * ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt (c * (t - s))) * Real.exp (c / (8 * T)))
  have hsum :
      (∑' k : Fin d → ℤ, a k * ∑' n : ℕ, W n *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)}, L j.1) ≤
        weightedLatticeDyadicCoefficient (c / (8 * T)) d * ∑' k, a k * L k := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    simp_rw [mul_left_comm (a _) (W _), ENNReal.tsum_mul_left]
    exact tsum_dyadic_latticeExponentialWeight_neighborhood_le
      (div_pos hc (by positivity)) hlambda hlambdaone L
  calc
    _ = C * (∑' k : Fin d → ℤ, a k * ∑' n : ℕ, W n *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)}, L j.1) := by
      change (∑' k : Fin d → ℤ, a k * (C * ∑' n : ℕ, W n *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)}, L j.1)) = _
      simp only [mul_left_comm (a _) C, ENNReal.tsum_mul_left]
    _ ≤ C * (weightedLatticeDyadicCoefficient (c / (8 * T)) d * ∑' k, a k * L k) :=
      mul_le_mul' le_rfl hsum
    _ = _ := by
      dsimp only [C, weightedSpatialCollisionCoefficient, a, L]
      rw [collisionLocalization_timeFactor_eq_rpow hc.le (sub_pos.mpr hst) T,
        ENNReal.ofReal_mul (by positivity)]
      ring

end

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The actual solution makes each density-cell majorant time measurable
before weighted lattice/time interchange. The resulting integrated bound
uses the exact coefficient and actual weighted density sum, possibly infinite. -/
theorem FiniteIntervalClassicalBoltzmannSolution.tsum_weighted_lintegral_spatialEssentialDuhamelDyadicMajorant_le
    {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (betaBase A : ℝ) {c lambda : ℝ} (hc : 0 < c)
    (hlambda : 0 ≤ lambda) (hlambdaone : lambda ≤ 1)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ∫⁻ s in Ioc 0 t, spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k s) ≤
      ∫⁻ s in Ioc 0 t, weightedSpatialCollisionCoefficient betaBase A c T d *
        ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
          ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
            ⨆ v : Boltzmann.Velocity d, essSup
              (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s) (f s) (x, v))
              (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  have hm (k : Fin d → ℤ) :
      AEMeasurable (spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k)
        (volume.restrict (Ioc 0 t)) := by
    have hfull :
        AEMeasurable (spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k)
          (volume.restrict (paperSolutionTimeInterval T)) :=
      aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
        (solution.measurable_spatialEssentialDuhamelDyadicMajorant_on_interval
          eta heta betaBase A c t k)
    exact hfull.mono_measure (Measure.restrict_mono
      (fun s hs ↦ (show s ∈ paperSolutionTimeInterval T from ⟨hs.1.le, hs.2.trans ht.2⟩)) le_rfl)
  have hweighted (k : Fin d → ℤ) : AEMeasurable
      (fun s : ℝ ↦ ENNReal.ofReal (latticeExponentialWeight lambda k) *
        spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k s)
      (volume.restrict (Ioc 0 t)) := measurable_const.aemeasurable.mul (hm k)
  calc
    _ = ∑' k : Fin d → ℤ, ∫⁻ s in Ioc 0 t,
        ENNReal.ofReal (latticeExponentialWeight lambda k) *
          spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k s := by
      congr 1
      funext k
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ s in Ioc 0 t, ∑' k : Fin d → ℤ,
        ENNReal.ofReal (latticeExponentialWeight lambda k) *
          spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k s :=
      (lintegral_tsum hweighted).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      rw [← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
      exact tsum_weighted_spatialEssentialDuhamelDyadicMajorant_le hc
        (hs.1.trans (hs.2.trans_le ht.2)) hs.2 hlambda hlambdaone eta f betaBase A

/-- Summing the PROVED actual local Duhamel inequalities yields the
weighted global spatial-essential evolution comparison. The free term is
still literal; no propagated bound or finite norm is an input. -/
theorem FiniteIntervalClassicalBoltzmannSolution.tsum_weighted_iSup_essSup_position_duhamel_le
    {d : ℕ} {T A b c betaBase lambda : ℝ} {eta : ℝ → ℝ}
    {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d) (hb : 0 < b) (hc : 0 < c)
    (hlambda : 0 ≤ lambda) (hlambdaone : lambda ≤ 1)
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hlower : ∀ s ∈ paperSolutionTimeInterval T, b ≤ eta s)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight (eta s) z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (hbase : betaBase ≤ eta t)
    (hdecay : ∀ s ∈ Ioo 0 t, eta t - eta s ≤ -(c * (t - s))) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦ bolIntegrand (eta t) (f t) (x, v))
        (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        ⨆ v : Boltzmann.Velocity d, essSup
          (fun x : Boltzmann.Position d ↦ bolIntegrand (eta t) (transportDensity t initial) (x, v))
          (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) +
      ∫⁻ s in Ioc 0 t, weightedSpatialCollisionCoefficient betaBase A c T d *
        ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
          ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
            ⨆ v : Boltzmann.Velocity d, essSup
              (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s) (f s) (x, v))
              (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  calc
    _ ≤ ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        ((⨆ v : Boltzmann.Velocity d, essSup
          (fun x : Boltzmann.Position d ↦ bolIntegrand (eta t) (transportDensity t initial) (x, v))
          (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) +
          ∫⁻ s in Ioc 0 t, spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k s) :=
      ENNReal.tsum_le_tsum fun k ↦ mul_le_mul' le_rfl
        (solution.iSup_essSup_position_duhamel_le_dyadic_of_essSup
          hd hcover hb hc hlower bound t ht hbase hdecay k)
    _ = (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        ⨆ v : Boltzmann.Velocity d, essSup
          (fun x : Boltzmann.Position d ↦ bolIntegrand (eta t) (transportDensity t initial) (x, v))
          (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) +
        ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
          ∫⁻ s in Ioc 0 t, spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k s := by
      simp only [mul_add, ENNReal.tsum_add]
    _ ≤ _ := add_le_add le_rfl
      (solution.tsum_weighted_lintegral_spatialEssentialDuhamelDyadicMajorant_le
        eta heta betaBase A hc hlambda hlambdaone t ht)

end

end Boltzmann.Kinetic
