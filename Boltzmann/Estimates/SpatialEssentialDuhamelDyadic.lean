module

public import Boltzmann.Estimates.SpatialEssentialDuhamelComparison
public import Boltzmann.Estimates.FixedVelocitySpatialEssentialLoss
public import Boltzmann.Estimates.SpatialEssentialTimeLSC

/-!
# Actual local Duhamel evolution bounded by dyadic spatial-essential cells

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual Duhamel formula (A.6) and estimates (A.7)--(A.10).
The density and original finite interval-classical solution are unchanged.
The literal all-velocity spatial-essential Duhamel comparison is followed
by the proved physical collision localization at strictly earlier times.
The excluded diagonal is removed only by the actual null-measure equality
between the open and half-open time restrictions, not by claiming a kernel
bound at the diagonal.

The displayed dyadic carrier is exactly the nearby lattice carrier with
radius 2^n+2; the full unnormalized collision sphere, one source amplitude,
factor two, and actual partner Gaussian mass are unchanged. A positive
fixed lower source weight derives the fixed-weight input needed for genuine
original time integrability before FTC. No such integrability is assumed.

Under continuous eta, the density-cell majorant itself is time measurable
from original characteristic continuity and proved cell lower semicontinuity.
No time measurability of the uncountable Q-cell supremum is asserted. All
comparisons are extended, require no finite norm or desired evolution bound,
and do not identify spatial essential suprema with ordinary suprema.
The physical time carrier and the zero-target/singleton cases are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The literal local density-cell majorant after the actual collision
integration, with the unchanged dyadic neighborhood and full-sphere mass. -/
def spatialEssentialDuhamelDyadicMajorant {d : ℕ}
    (eta : ℝ → ℝ) (f : TimeDependentDensity d) (betaBase A c T t : ℝ)
    (k : Fin d → ℤ) (s : ℝ) : ℝ≥0∞ :=
  2 * collisionLocalizationMass betaBase d * ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt (c * (t - s))) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          ⨆ v : Boltzmann.Velocity d, essSup
            (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s) (f s) (x, v))
            (volume.restrict {x | ‖x - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)})

end

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- At a genuinely earlier physical time, the actual interval operator is
the physical collision operator at the exact backward characteristic.
Its all-velocity spatial cell essential bound has the literal dyadic form. -/
theorem FiniteIntervalClassicalBoltzmannSolution.iSup_essSup_position_intervalDuhamelIntegrand_le_dyadic
    {d : ℕ} {T A c betaBase s t : ℝ} {eta : ℝ → ℝ}
    {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hcover : LatticeBallsCover d) (hc : 0 < c)
    (bound : ∀ a ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight (eta a) z * f a z)
        volume ≤ ENNReal.ofReal A)
    (hs : s ∈ Ioo 0 t) (htT : t ≤ T) (hbase : betaBase ≤ eta t)
    (hdecay : eta t - eta s ≤ -(c * (t - s))) (k : Fin d → ℤ) :
    (⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ maxwellianWeight (eta t) (x, v) * ENNReal.ofReal
        |intervalDuhamelIntegrand T f solution.equation.collision_finite t (x, v) s|)
      (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k s := by
  have hsT : s ∈ paperSolutionTimeInterval T := ⟨hs.1.le, hs.2.le.trans htT⟩
  have hr : 0 < t - s := sub_pos.mpr hs.2
  have hrT : t - s ≤ T := (sub_le_self t hs.1.le).trans htT
  have hneg : s - t = -(t - s) := by ring
  apply iSup_le
  intro v
  refine essSup_le_of_ae_le _ ?_
  filter_upwards
    [forall_velocity_ae_position_maxwellianWeight_mul_ofReal_abs_collisionOperator_characteristic_le_spatialEssential_dyadic_of_essSup
      hcover hc hr hrT hbase hdecay (solution.measurable_on_interval s hsT)
      (bound s hsT) k v] with x hx
  have hphysical := hx (solution.equation.collision_finite s hsT (x - (t - s) • v, v))
  rw [intervalDuhamelIntegrand,
    intervalCollisionOperator_of_mem T f solution.equation.collision_finite s hsT]
  simpa only [spatialEssentialDuhamelDyadicMajorant, freeTransport, hneg,
    neg_smul, ← sub_eq_add_neg] using hphysical

/-- Actual original local Duhamel evolution is dominated by the free
cell and the integrated dyadic density-cell majorant. The fixed positive
source weight is derived from the lower bound on eta, not an extra cap.
The collision localization is used only off the null endpoint diagonal. -/
theorem FiniteIntervalClassicalBoltzmannSolution.iSup_essSup_position_duhamel_le_dyadic_of_essSup
    {d : ℕ} {T A b c betaBase : ℝ} {eta : ℝ → ℝ}
    {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d) (hb : 0 < b) (hc : 0 < c)
    (hlower : ∀ s ∈ paperSolutionTimeInterval T, b ≤ eta s)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight (eta s) z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (hbase : betaBase ≤ eta t)
    (hdecay : ∀ s ∈ Ioo 0 t, eta t - eta s ≤ -(c * (t - s))) (k : Fin d → ℤ) :
    (⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand (eta t) (f t) (x, v))
      (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      (⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦ bolIntegrand (eta t) (transportDensity t initial) (x, v))
        (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) +
      ∫⁻ s in Ioc 0 t, spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k s := by
  have hfixed : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A := by
    intro s hs
    apply le_trans (essSup_mono_ae (Filter.Eventually.of_forall (fun z ↦ ?_))) (bound s hs)
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (hlower s hs) (sq_nonneg ‖z.2‖)
  apply (solution.iSup_essSup_position_duhamel_le_of_essSup hd hb hfixed t ht (eta t) k).trans
  apply add_le_add le_rfl
  apply lintegral_mono_ae
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  exact solution.iSup_essSup_position_intervalDuhamelIntegrand_le_dyadic
    hcover hc bound hs ht.2 hbase (hdecay s hs) k

/-- Unlike the uncountable collision-cell supremum, this actual dyadic
density-cell majorant is genuinely time measurable when eta is continuous
on the physical interval. Only the original characteristic continuity is
used for the density-cell lower semicontinuity; no norm is assumed finite. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_spatialEssentialDuhamelDyadicMajorant_on_interval
    {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (betaBase A c t : ℝ) (k : Fin d → ℤ) :
    Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      spatialEssentialDuhamelDyadicMajorant eta f betaBase A c T t k s.1) := by
  have hsum : LowerSemicontinuous
      (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
        ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
          ∑' j : {j : Fin d → ℤ //
            ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
            ⨆ v : Boltzmann.Velocity d, essSup
              (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s.1) (f s.1) (x, v))
              (volume.restrict {x | ‖x - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)})) := by
    apply lowerSemicontinuous_tsum
    intro n
    have hinner : LowerSemicontinuous
      (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          ⨆ v : Boltzmann.Velocity d, essSup
            (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s.1) (f s.1) (x, v))
            (volume.restrict {x | ‖x - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)})) :=
      lowerSemicontinuous_tsum fun j ↦
        solution.lowerSemicontinuous_iSup_essSup_position_on_interval eta heta j.1
    exact (ENNReal.continuous_const_mul
      (a := ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)))
      ENNReal.ofReal_ne_top).comp_lowerSemicontinuous hinner
        (fun _ _ h ↦ mul_le_mul' le_rfl h)
  have htime : Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      ENNReal.ofReal ((2 / Real.sqrt (c * (t - s.1))) * Real.exp (c / (8 * T)))) := by
    fun_prop
  exact (measurable_const.mul htime).mul hsum.measurable

end

end Boltzmann.Kinetic
