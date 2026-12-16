module

public import Boltzmann.Estimates.DensityDifferenceDuhamelSummation
public import Boltzmann.Estimates.ENNHalfSingularConversion

/-!
# Pointwise uniqueness of two actual mild solutions in a finite Bol class

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, actual equation (1.13), Duhamel formula (A.6) and the
half-singular comparison after (A.10). This derived uniqueness statement
uses the explicitly specified decreasing Gaussian weight and finite
ordinary density-norm class. Both densities and the same initial datum
remain fixed throughout.

Actual difference-norm finiteness, scalar time measurability and the true
half-kernel integrability are DERIVED before extended-to-real conversion.
The actual two-solution Duhamel comparison has zero initial difference;
the proved bounded scalar Volterra theorem forces its actual norm to zero.
Literal unit-cell coverage then yields equality at EVERY phase point,
using both actual density finiteness facts before real-value injectivity.
The zero horizon uses the original exact initial equalities directly.

This generic comparison does not construct an iterate, assume or prove
everywhere spatial differentiability, or claim general weak/classical
solution-class equivalence. Its finite density norms and Gaussian bounds
are explicit comparison-class hypotheses, not hidden existence claims.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Same-initial actual mild solutions in the specified finite ordinary
Bol/Gaussian comparison class coincide pointwise on the full closed
interval. No actual difference bound or difference time-integrability
is an additional premise. -/
theorem IntervalMildBoltzmannSolution.eq_on_interval_of_finite_bolNorm_gaussian
    {d : ℕ} {T betaBase c : ℝ} {eta : ℝ → ℝ}
    {initial : NonnegativePhaseDensity d} {f g : TimeDependentDensity d}
    {C Mf Mg : ℝ≥0∞}
    (solutionF : IntervalMildBoltzmannSolution T initial f)
    (solutionG : IntervalMildBoltzmannSolution T initial g)
    (hT : 0 ≤ T) (hbasePos : 0 < betaBase) (hc : 0 < c)
    (hC : C ≠ ⊤) (hMf : Mf ≠ ⊤) (hMg : Mg ≠ ⊤)
    (hcover : LatticeBallsCover d)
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
    (sourceF : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ C * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)))
    (sourceG : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      g s z ≤ C * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)))
    (hnormF : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (eta s) (f s) ≤ Mf)
    (hnormG : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (eta s) (g s) ≤ Mg)
    (hbase : ∀ t ∈ paperSolutionTimeInterval T, betaBase ≤ eta t)
    (hdecay : ∀ t ∈ paperSolutionTimeInterval T, ∀ s ∈ Ioo 0 t,
      eta t - eta s ≤ -(c * (t - s))) :
    ∀ t ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d, f t z = g t z := by
  by_cases hzero : T = 0
  · intro t ht z
    have htzero : t = 0 := le_antisymm (ht.2.trans_eq hzero) ht.1
    subst t
    rw [solutionF.initial_eq, solutionG.initial_eq]
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
  let K := spatialIncrementBolCollisionCoefficient betaBase c T C d
  let U : ℝ → ℝ≥0∞ := fun s ↦ bolNorm (eta s)
    (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |(f s z).toReal - (g s z).toReal|)
  have hfFinite : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≠ ⊤ := fun s hs z ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (sourceF s hs z)
  have hgFinite : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      g s z ≠ ⊤ := fun s hs z ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (sourceG s hs z)
  have hpre (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :=
    bolNorm_densityDifference_finite_real_bounds_of_bolNorm_le
      (hfFinite s hs) (hgFinite s hs) hMf hMg (hnormF s hs) (hnormG s hs)
  have hU : ∀ s ∈ Icc 0 T, U s ≠ ⊤ := fun s hs ↦ (hpre s hs).2.1
  have hmeas : AEStronglyMeasurable (fun s ↦ (U s).toReal) (volume.restrict (Icc 0 T)) :=
    (measurable_densityDifference_bolNorms_on_interval
      heta hfSpatial hgSpatial hfChar hgChar).2.2.2
  have htime (t : ℝ) (ht : t ∈ Icc 0 T) : IntervalIntegrable
      (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (U s).toReal) volume 0 t :=
    intervalIntegrable_halfSingularKernel_bolNorm_densityDifference_of_bolNorm_le
      hfFinite hgFinite hMf hMg hnormF hnormG heta hfSpatial hgSpatial hfChar hgChar ht
  have hK : K ≠ ⊤ := spatialIncrementBolCollisionCoefficient_ne_top hbasePos hc hTpos hC
  have hvolterra (t : ℝ) (ht : t ∈ Icc 0 T) :
      (U t).toReal ≤ 0 + K.toReal *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * (U s).toReal := by
    have hext := solutionF.bolNorm_densityDifference_volterra solutionG
      hf hg heta hfSpatial hgSpatial hfChar hgChar hcover hc sourceF sourceG
      t ht (hbase t ht) (hdecay t ht)
    have hbound : U t ≤ (0 : ℝ≥0∞) +
        ∫⁻ s in Ioc 0 t, K * ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * U s := by
      have hfree : bolNorm (eta t) (transportDensity t
          (fun z : Boltzmann.PhasePoint d ↦
            ENNReal.ofReal |(initial z).toReal - (initial z).toReal|)) = 0 := by
        simp [bolNorm, bolLocalSup, bolIntegrand, transportDensity]
      rw [hfree] at hext
      simpa only [← neg_div] using hext
    simpa only [ENNReal.toReal_zero] using
      toReal_le_add_halfSingularIntegral_of_ennreal_le hK hU ht (htime t ht)
        (by simp : (0 : ℝ≥0∞) ≠ ⊤) hbound
  intro t ht z
  have hcomparison := le_two_mul_exp_of_nonneg_bounded_halfSingularVolterra
    hT (by norm_num : (0 : ℝ) ≤ 0) ENNReal.toReal_nonneg
    hmeas (fun s hs ↦ (hpre s hs).2.2) hvolterra t ht
  have hrealzero : (U t).toReal = 0 :=
    le_antisymm (by simpa only [mul_zero, zero_mul] using hcomparison) ENNReal.toReal_nonneg
  have hnormzero : U t = 0 := by
    rw [← ENNReal.ofReal_toReal (hU t ht), hrealzero, ENNReal.ofReal_zero]
  let delta : NonnegativePhaseDensity d := fun w ↦
    ENNReal.ofReal |(f t w).toReal - (g t w).toReal|
  obtain ⟨k, hk⟩ := hcover z.1
  have hcell : bolLocalSup (eta t) delta k ≤ U t := ENNReal.le_tsum k
  have hpoint : delta z ≤ 0 := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-eta t * ‖z.2‖ ^ 2)) * bolLocalSup (eta t) delta k :=
        le_gaussian_mul_bolLocalSup delta k hk
      _ ≤ ENNReal.ofReal (Real.exp (-eta t * ‖z.2‖ ^ 2)) * U t := mul_le_mul' le_rfl hcell
      _ = 0 := by rw [hnormzero, mul_zero]
  have hdiff : (f t z).toReal = (g t z).toReal := by
    have habs : |(f t z).toReal - (g t z).toReal| ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp (le_antisymm hpoint bot_le)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _)))
  exact (ENNReal.toReal_eq_toReal_iff' (hfFinite t ht z) (hgFinite t ht z)).mp hdiff

end

end Boltzmann.Kinetic
