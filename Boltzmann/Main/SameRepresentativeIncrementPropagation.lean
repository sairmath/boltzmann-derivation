module

public import Boltzmann.Main.SameRepresentativeReservedGaussian
public import Boltzmann.Main.SameRepresentativeReservedNorm
public import Boltzmann.Estimates.SpatialIncrementDuhamelSummation
public import Boltzmann.Estimates.SpatialIncrementNormPreliminary
public import Boltzmann.Main.InitialIncrementFreeTransport
public import Boltzmann.Estimates.ENNHalfSingularConversion

/-!
# Uniform small-shift ordinary increment propagation for the same density

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual spatial increment, local mean-value free term,
localization (A.9)--(A.10), and ensuing half-singular Volterra comparison.

The SPECIFIED representative is never selected again. Its already proved
spatial representation fields transfer the original reserved Gaussian cap
and the original reserved-weight ordinary density norm. This genuine finite
density norm supplies a preliminary finite increment norm, restricted time
measurability and actual singular-product integrability BEFORE converting
the actual extended Volterra inequality to real values. The exact initial
increment has a bound linear in the shift from the original JOINT initial
regularity, not a constant summed over infinitely many cells.

The existing measurable bounded scalar comparison then removes the
preliminary shift-dependent bound. The final coefficient depends only on
the original numerical inputs and dimension, not on the shift, time or
representative. The same reserved schedule stays above the unchanged target
beta. Positive horizon is explicit, and all times in its closed interval,
including zero, are retained. No increment norm bound, time integrability,
Volterra comparison, desired gradient norm, full (A.5), or everywhere spatial
differentiability is assumed. The literal cover remains explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Statistical MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The numerical small-shift coefficient, using the derived radius `1+2*(d+1)`
lattice neighborhood and the actual four-term collision coefficient. Finiteness of
the inner collision coefficient is established before its use below. -/
def theoremOneSpatialIncrementBolCoefficient (beta T A B₀ : ℝ) (d : ℕ) : ℝ≥0∞ :=
  let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
    gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
  let F := theoremOneFreeTransportCoefficient beta T d *
    (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 1 + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
      ENNReal.ofReal B₀
  let K := spatialIncrementBolCollisionCoefficient beta (beta / (2 * (T + 1))) T C d
  ENNReal.ofReal (2 * F.toReal * Real.exp ((1 + 2 * K.toReal * Real.sqrt Real.pi) ^ 2 * T))

/-- The final displayed coefficient is finite. The propagation proof also
establishes finiteness of its constituent extended coefficients before any
real conversion, rather than obtaining it from `toReal`. -/
theorem theoremOneSpatialIncrementBolCoefficient_ne_top (beta T A B₀ : ℝ) (d : ℕ) :
    theoremOneSpatialIncrementBolCoefficient beta T A B₀ d ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- The SAME representative's actual ordinary spatial-increment norm is
uniformly linear in every shift of norm at most one, at the reserved weight
still above beta. All scalar comparison hypotheses are derived from the
original source and the specified representative's actual fields. -/
theorem theoremOneClassical_sameRepresentative_bolNorm_spatialDensityIncrement_le
    {d : ℕ} {beta T A B₀ : ℝ} {f q : TimeDependentDensity d}
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 < T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (mild : IntervalMildBoltzmannSolution T f₀ q)
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (spatial : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ q s (x, v)))
    (equal : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v))
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (h : Boltzmann.Position d) (hh : ‖h‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    bolNorm (theoremOneReservedWeight beta T t) (fun z : Boltzmann.PhasePoint d ↦
      ENNReal.ofReal |spatialDensityIncrement (q t) h z.1 z.2|) ≤
        ENNReal.ofReal ‖h‖ * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d := by
  let eta := theoremOneReservedWeight beta T
  let c := beta / (2 * (T + 1))
  let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
    gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
  let F := theoremOneFreeTransportCoefficient beta T d *
    (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 1 + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
      ENNReal.ofReal B₀
  let K := spatialIncrementBolCollisionCoefficient beta c T C d
  let M := theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d
  let U : ℝ → ℝ≥0∞ := fun s ↦ bolNorm (eta s) (fun z : Boltzmann.PhasePoint d ↦
    ENNReal.ofReal |spatialDensityIncrement (q s) h z.1 z.2|)
  have hp := theoremOneReservedWeight_properties hbeta hT.le
  have hCsource := theoremOneClassical_sameRepresentative_pointwise_gaussian_preliminary
    f₀ solution hd hcover (gamma := 3 * beta / 2) (by positivity) (by linarith)
    hT.le bound regularity spatial equal
  have hC : C ≠ ⊤ := hCsource.1
  have hsource : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      q s z ≤ C * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)) := by
    intro s hs z
    have hsbound := hCsource.2 s hs z
    rw [ENNReal.ofReal_toReal hC] at hsbound
    apply hsbound.trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hp.2.2.1 s hs).2.1) (sq_nonneg _)
  have hfinite : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      q s z ≠ ⊤ := fun s hs z ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hsource s hs z)
  have hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (q s (x, v)).toReal) := by
    intro s hs v
    exact ENNReal.continuousOn_toReal.comp_continuous (spatial s hs v)
      (fun x ↦ hfinite s hs (x, v))
  have hM : M ≠ ⊤ := theoremOneSpatialEssentialDensityCoefficient_ne_top beta T A B₀ d
  have hnorm : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (eta s) (q s) ≤ M := by
    intro s hs
    exact (theoremOneClassical_sameRepresentative_reserved_bolNorm_le_and_ne_top
      f₀ solution hd hcover hbeta hT.le bound regularity hs (q s)
      (spatial s hs) (equal s hs)).1
  have hpre (s : ℝ) (hs : s ∈ Icc 0 T) :=
    bolNorm_spatialDensityIncrement_finite_real_bounds_of_bolNorm_le
      hcover (hfinite s hs) hM (hnorm s hs) h
  have hU : ∀ s ∈ Icc 0 T, U s ≠ ⊤ := fun s hs ↦ (hpre s hs).2.1
  have hmeas : AEStronglyMeasurable (fun s ↦ (U s).toReal) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_bolNorm_spatialDensityIncrement_toReal
      hp.2.2.2.1.continuousOn hspatial hchar h
  have htime (s : ℝ) (hs : s ∈ Icc 0 T) : IntervalIntegrable
      (fun u : ℝ ↦ (s - u) ^ (-1 / 2 : ℝ) * (U u).toReal) volume 0 s :=
    intervalIntegrable_halfSingularKernel_bolNorm_spatialDensityIncrement_of_bolNorm_le
      hcover hfinite hM hnorm hp.2.2.2.1.continuousOn hspatial hchar h hs
  have hK : K ≠ ⊤ := spatialIncrementBolCollisionCoefficient_ne_top hbeta hp.1 hT hC
  have hF : F ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (theoremOneFreeTransportCoefficient_ne_top hbeta hT.le d)
      (by simp)) ENNReal.ofReal_ne_top
  have hvolterra (s : ℝ) (hs : s ∈ Icc 0 T) :
      (U s).toReal ≤ ‖h‖ * F.toReal + K.toReal *
        ∫ u in (0 : ℝ)..s, (s - u) ^ (-1 / 2 : ℝ) * (U u).toReal := by
    have hdecay : ∀ u ∈ Ioo 0 s, eta s - eta u ≤ -(c * (s - u)) := by
      intro u _
      rw [hp.2.2.2.2 u s]
      exact le_of_eq (by ring)
    have hext := mild.bolNorm_spatialDensityIncrement_volterra hq
      hp.2.2.2.1.continuousOn hspatial hchar hcover hp.1 hsource s hs
      (hp.2.2.1 s hs).1 hdecay h
    simp only [← neg_div] at hext
    have hfree := theoremOneClassical_reserved_bolNorm_initialIncrement_freeTransport_le
      hcover hbeta hT.le f₀ regularity hs h hh
    have hbound : U s ≤ ENNReal.ofReal ‖h‖ * F +
        ∫⁻ u in Ioc 0 s, K * ENNReal.ofReal ((s - u) ^ (-1 / 2 : ℝ)) * U u := by
      apply hext.trans
      apply add_le_add _ le_rfl
      exact hfree
    have hreal := toReal_le_add_halfSingularIntegral_of_ennreal_le hK hU hs (htime s hs)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF) hbound
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg h)] using hreal
  have hcomparison := le_two_mul_exp_of_nonneg_bounded_halfSingularVolterra
    hT.le (mul_nonneg (norm_nonneg h) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    hmeas (fun s hs ↦ (hpre s hs).2.2) hvolterra t ht
  have huniform : (U t).toReal ≤ ‖h‖ *
      (2 * F.toReal * Real.exp ((1 + 2 * K.toReal * Real.sqrt Real.pi) ^ 2 * T)) := by
    calc
      _ ≤ 2 * (‖h‖ * F.toReal) *
          Real.exp ((1 + 2 * K.toReal * Real.sqrt Real.pi) ^ 2 * t) := hcomparison
      _ ≤ 2 * (‖h‖ * F.toReal) *
          Real.exp ((1 + 2 * K.toReal * Real.sqrt Real.pi) ^ 2 * T) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _))
      _ = _ := by ring
  change U t ≤ _
  rw [← ENNReal.ofReal_toReal (hU t ht)]
  simpa only [theoremOneSpatialIncrementBolCoefficient, F, K, C, c,
    ENNReal.ofReal_mul (norm_nonneg h)] using ENNReal.ofReal_le_ofReal huniform

end

end Boltzmann.Main
