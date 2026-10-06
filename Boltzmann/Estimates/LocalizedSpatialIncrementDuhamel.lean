module

public import Boltzmann.Estimates.DyadicSpatialIncrementCollision
public import Boltzmann.Estimates.SpatialTranslationDuhamel

/-!
# Actual localized spatial-increment Duhamel comparison

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual equation, Duhamel formula (A.6), and four-term
spatial-increment counterpart of the localization steps (A.7)--(A.10).

The specified mild density is unchanged. Both actual time integrabilities
come from its existing mild record BEFORE subtraction; their difference
is genuinely integrable and the initial term is the transported ACTUAL
initial spatial increment. The physical collision difference is identified
only at admitted integration times and uses the same physical certificates.

The local comparison preserves the literal ordinary closed-cell supremum,
the actual increment density, radius 2^n+2, Gaussian dyadic weights, full
sphere, and exact factor four times one background amplitude. The positive
gap estimate is used only on Ioo 0 t; the missing diagonal is removed by
the genuine null-measure equality with Ioc 0 t, not a diagonal bound.

The extended time integral needs no measurable or integrable uncountable
local supremum premise. No global Lipschitz constant replaces the actual
local increment, and no desired local evolution inequality is assumed.
The weight schedule remains explicit, so a reserve above the original
target beta can be used without replacing that target by beta/2.
There is no lattice summation, Gronwall, gradient estimate or complete
(A.5) conclusion here. Zero time and the singleton interval are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The literal dyadic neighboring-cell majorant for the ACTUAL spatial
increment density after full partner-velocity and sphere integration. -/
def spatialIncrementDuhamelDyadicMajorant {d : ℕ}
    (eta : ℝ → ℝ) (q : TimeDependentDensity d) (betaBase c T t : ℝ)
    (C : ℝ≥0∞) (h : Boltzmann.Position d) (k : Fin d → ℤ) (s : ℝ) : ℝ≥0∞ :=
  4 * collisionLocalizationMass betaBase d * C *
    ENNReal.ofReal ((2 / Real.sqrt (c * (t - s))) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup (eta s)
            (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |spatialDensityIncrement (q s) h z.1 z.2|) j.1

end

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d} {q : TimeDependentDensity d}

/-- Subtract the SAME density's two actual Duhamel formulas only after
obtaining both genuine time integrabilities. Every admitted point and time,
including zero, retains the actual initial translation increment. -/
theorem IntervalMildBoltzmannSolution.spatialDensityIncrement_duhamel
    (solution : IntervalMildBoltzmannSolution T initial q)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T)
    (h : Boltzmann.Position d) (z : Boltzmann.PhasePoint d) :
    IntervalIntegrable
        (intervalDuhamelIntegrand T q solution.collision_finite t (z.1 + h, z.2)) volume 0 t ∧
    IntervalIntegrable
        (intervalDuhamelIntegrand T q solution.collision_finite t z) volume 0 t ∧
    IntervalIntegrable (fun s ↦
      intervalDuhamelIntegrand T q solution.collision_finite t (z.1 + h, z.2) s -
        intervalDuhamelIntegrand T q solution.collision_finite t z s) volume 0 t ∧
    spatialDensityIncrement (q t) h z.1 z.2 =
      spatialDensityIncrement initial h (z.1 - t • z.2) z.2 +
        ∫ s in (0 : ℝ)..t,
          intervalDuhamelIntegrand T q solution.collision_finite t (z.1 + h, z.2) s -
            intervalDuhamelIntegrand T q solution.collision_finite t z s := by
  have hshift := solution.integrand_intervalIntegrable t ht (z.1 + h, z.2)
  have hbase := solution.integrand_intervalIntegrable t ht z
  refine ⟨hshift, hbase, hshift.sub hbase, ?_⟩
  have shifted := solution.duhamel t ht (z.1 + h, z.2)
  have base := solution.duhamel t ht z
  rw [intervalIntegral.integral_sub hshift hbase]
  simp only [transportDensity_apply, freeTransport, neg_smul, ← sub_eq_add_neg] at shifted base
  have hposition : z.1 + h - t • z.2 = z.1 - t • z.2 + h := by abel
  rw [hposition] at shifted
  unfold spatialDensityIncrement
  rw [shifted, base]
  ring

/-- The actual ordinary closed-cell increment is bounded by its transported
initial increment and the time integral of literal dyadic neighboring
increment cells. No local-supremum measurability, finiteness, or desired
evolution inequality is assumed; physical localization is strictly off-diagonal. -/
theorem IntervalMildBoltzmannSolution.bolLocalSup_spatialDensityIncrement_le_dyadic
    (solution : IntervalMildBoltzmannSolution T initial q)
    {eta : ℝ → ℝ} {betaBase c : ℝ} {C : ℝ≥0∞}
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (hcover : LatticeBallsCover d) (hc : 0 < c)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      q s z ≤ C * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)))
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (hbase : betaBase ≤ eta t)
    (hdecay : ∀ s ∈ Ioo 0 t, eta t - eta s ≤ -(c * (t - s)))
    (h : Boltzmann.Position d) (k : Fin d → ℤ) :
    bolLocalSup (eta t)
        (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |spatialDensityIncrement (q t) h z.1 z.2|) k ≤
      bolLocalSup (eta t) (transportDensity t
        (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |spatialDensityIncrement initial h z.1 z.2|)) k +
      ∫⁻ s in Ioc 0 t, spatialIncrementDuhamelDyadicMajorant eta q betaBase c T t C h k s := by
  apply iSup_le
  rintro ⟨z, hz⟩
  obtain ⟨_, _, hL1, heq⟩ := solution.spatialDensityIncrement_duhamel t ht h z
  let H : ℝ → ℝ := fun s ↦
    intervalDuhamelIntegrand T q solution.collision_finite t (z.1 + h, z.2) s -
      intervalDuhamelIntegrand T q solution.collision_finite t z s
  have hintegral : ENNReal.ofReal |∫ s in (0 : ℝ)..t, H s| ≤
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal |H s| := by
    rw [intervalIntegral.integral_of_le ht.1]
    simpa only [Real.enorm_eq_ofReal_abs] using
      enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc 0 t)) H
  have hfree : maxwellianWeight (eta t) z *
      ENNReal.ofReal |spatialDensityIncrement initial h (z.1 - t • z.2) z.2| ≤
        bolLocalSup (eta t) (transportDensity t
          (fun a : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |spatialDensityIncrement initial h a.1 a.2|)) k := by
    have hpoint := le_iSup (fun a : {a : Boltzmann.PhasePoint d //
      ‖a.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦ bolIntegrand (eta t) (transportDensity t
        (fun a : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |spatialDensityIncrement initial h a.1 a.2|)) a.1)
      ⟨z, hz⟩
    simpa only [bolLocalSup, bolIntegrand, transportDensity_apply, freeTransport,
      neg_smul, ← sub_eq_add_neg] using hpoint
  have hlocal : (∫⁻ s in Ioc 0 t, maxwellianWeight (eta t) z * ENNReal.ofReal |H s|) ≤
      ∫⁻ s in Ioc 0 t, spatialIncrementDuhamelDyadicMajorant eta q betaBase c T t C h k s := by
    apply lintegral_mono_ae
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    have hsT : s ∈ paperSolutionTimeInterval T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hr : 0 < t - s := sub_pos.mpr hs.2
    have hrT : t - s ≤ T := (sub_le_self t hs.1.le).trans ht.2
    dsimp only [H]
    rw [intervalDuhamelIntegrand_spatial_sub_eq_collisionOperator T q
      solution.collision_finite t z h s hsT]
    exact maxwellianWeight_mul_abs_collisionOperator_spatial_sub_characteristic_le_dyadic_of_pointwise_gaussian
      hcover hc hr hrT hbase (hdecay s hs) (hq s hsT) (source s hsT) h k z.1 z.2 hz
      (solution.collision_finite s hsT (z.1 - (t - s) • z.2, z.2))
      (solution.collision_finite s hsT (z.1 - (t - s) • z.2 + h, z.2))
  have habs : ENNReal.ofReal |spatialDensityIncrement (q t) h z.1 z.2| ≤
      ENNReal.ofReal |spatialDensityIncrement initial h (z.1 - t • z.2) z.2| +
        ENNReal.ofReal |∫ s in (0 : ℝ)..t, H s| := by
    rw [heq]
    exact (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq
      (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
  calc
    _ ≤ maxwellianWeight (eta t) z *
        (ENNReal.ofReal |spatialDensityIncrement initial h (z.1 - t • z.2) z.2| +
          ENNReal.ofReal |∫ s in (0 : ℝ)..t, H s|) := mul_le_mul' le_rfl habs
    _ = maxwellianWeight (eta t) z *
        ENNReal.ofReal |spatialDensityIncrement initial h (z.1 - t • z.2) z.2| +
          maxwellianWeight (eta t) z * ENNReal.ofReal |∫ s in (0 : ℝ)..t, H s| := mul_add _ _ _
    _ ≤ _ + maxwellianWeight (eta t) z * (∫⁻ s in Ioc 0 t, ENNReal.ofReal |H s|) :=
      add_le_add hfree (mul_le_mul' le_rfl hintegral)
    _ = _ + ∫⁻ s in Ioc 0 t, maxwellianWeight (eta t) z * ENNReal.ofReal |H s| := by
      congr 1
      exact (lintegral_const_mul' (maxwellianWeight (eta t) z) _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := add_le_add le_rfl hlocal

end

end Boltzmann.Kinetic
