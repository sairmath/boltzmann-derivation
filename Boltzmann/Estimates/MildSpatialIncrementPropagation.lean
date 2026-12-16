module

public import Boltzmann.Estimates.SpatialIncrementDuhamelSummation
public import Boltzmann.Estimates.SpatialIncrementNormPreliminary
public import Boltzmann.Estimates.FreeTransportBolNorm
public import Boltzmann.Estimates.ENNHalfSingularConversion

/-!
# Actual ordinary small-shift propagation for a specified mild density

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the literal local cells in (1.15), actual spatial-increment
Duhamel/localization after (A.10), and the half-singular comparison.

The SAME supplied mild density and schedule beta0-c*t are retained.
The explicit finite uniform ordinary DENSITY norm gives actual increment
finiteness and a finite preliminary bound. The density's spatial and
characteristic continuity supplies actual increment time measurability;
the genuine half-kernel product is integrable BEFORE real conversion.

The only increment modulus supplied is for the ORIGINAL INITIAL data.
Actual free transport propagates that free term, with an additional 1
in its coefficient to include time zero. The genuine unweighted increment
Volterra inequality and bounded measurable scalar comparison then give a
uniform coefficient independent of shift, time and the preliminary density
norm bound. No evolving increment norm, time integrability, desired Volterra
inequality, derivative continuity, Gaussian reserve or new density is assumed.
This is an increment estimate only, not a gradient or complete (A.5) claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- An actual mild Gaussian density with a finite uniform ordinary density
norm propagates a finite INITIAL small-shift modulus. Every time in the
same closed interval and every shift of norm at most one are retained. -/
theorem IntervalMildBoltzmannSolution.bolNorm_spatialDensityIncrement_le_of_initial_modulus
    {d : ℕ} {T b c beta0 : ℝ} {C M G : ℝ≥0∞}
    {initial : NonnegativePhaseDensity d} {q : TimeDependentDensity d}
    (mild : IntervalMildBoltzmannSolution T initial q)
    (hT : 0 < T) (hb : 0 < b) (hc : 0 < c) (hbase : b ≤ beta0-c*T)
    (hcover : LatticeBallsCover d) (hC : C ≠ ⊤) (hM : M ≠ ⊤) (hG : G ≠ ⊤)
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d => (q s (x,v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ => (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      q s z ≤ C * ENNReal.ofReal (Real.exp (-(beta0-c*s)*‖z.2‖^2)))
    (hnorm : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (beta0-c*s) (q s) ≤ M)
    (initialModulus : ∀ h : Position d, ‖h‖ ≤ 1 →
      bolNorm beta0 (fun z : PhasePoint d =>
        ENNReal.ofReal |spatialDensityIncrement initial h z.1 z.2|) ≤
          ENNReal.ofReal ‖h‖ * G) :
    let F := 1 + ENNReal.ofReal (Real.exp (c/(8*T))) *
      dyadicBolLocalizationCoefficient (c/(8*T)) d
    let K := spatialIncrementBolCollisionCoefficient b c T C d
    ∀ h : Position d, ‖h‖ ≤ 1 → ∀ t ∈ Icc 0 T,
      bolNorm (beta0-c*t) (fun z : PhasePoint d =>
        ENNReal.ofReal |spatialDensityIncrement (q t) h z.1 z.2|) ≤
          ENNReal.ofReal ‖h‖ * ENNReal.ofReal
            (2 * (F*G).toReal * Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T)) ∧
      bolNorm (beta0-c*t) (fun z : PhasePoint d =>
        ENNReal.ofReal |spatialDensityIncrement (q t) h z.1 z.2|) ≠ ⊤ := by
  dsimp only
  let eta : ℝ → ℝ := fun s => beta0-c*s
  let F : ℝ≥0∞ := 1 + ENNReal.ofReal (Real.exp (c/(8*T))) *
    dyadicBolLocalizationCoefficient (c/(8*T)) d
  let K := spatialIncrementBolCollisionCoefficient b c T C d
  have heta : ContinuousOn eta (paperSolutionTimeInterval T) := by fun_prop
  have hfinite : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      q s z ≠ ⊤ := fun s hs z =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (source s hs z)
  have hK : K ≠ ⊤ := spatialIncrementBolCollisionCoefficient_ne_top hb hc hT hC
  have hF : F ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨by simp, freeTransport_bolNorm_coefficient_ne_top hc hT⟩
  have hFG : F*G ≠ ⊤ := ENNReal.mul_ne_top hF hG
  intro h hh t ht
  let U : ℝ → ℝ≥0∞ := fun s => bolNorm (eta s) (fun z : PhasePoint d =>
    ENNReal.ofReal |spatialDensityIncrement (q s) h z.1 z.2|)
  have hpre (s : ℝ) (hs : s ∈ Icc 0 T) :=
    bolNorm_spatialDensityIncrement_finite_real_bounds_of_bolNorm_le
      hcover (hfinite s hs) hM (hnorm s hs) h
  have hU : ∀ s ∈ Icc 0 T, U s ≠ ⊤ := fun s hs => (hpre s hs).2.1
  have hmeas : AEStronglyMeasurable (fun s => (U s).toReal) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_bolNorm_spatialDensityIncrement_toReal heta hspatial hchar h
  have htime (s : ℝ) (hs : s ∈ Icc 0 T) : IntervalIntegrable
      (fun u : ℝ => (s-u)^(-1/2 : ℝ)*(U u).toReal) volume 0 s :=
    intervalIntegrable_halfSingularKernel_bolNorm_spatialDensityIncrement_of_bolNorm_le
      hcover hfinite hM hnorm heta hspatial hchar h hs
  have hfree (s : ℝ) (hs : s ∈ Icc 0 T) :
      bolNorm (eta s) (transportDensity s (fun z : PhasePoint d =>
        ENNReal.ofReal |spatialDensityIncrement initial h z.1 z.2|)) ≤
          ENNReal.ofReal ‖h‖ * (F*G) := by
    let delta : NonnegativePhaseDensity d := fun z =>
      ENNReal.ofReal |spatialDensityIncrement initial h z.1 z.2|
    have htransport : bolNorm (eta s) (transportDensity s delta) ≤ F * bolNorm beta0 delta := by
      by_cases hs0 : s = 0
      · subst s
        have hz : transportDensity 0 delta = delta := by funext z; simp [transportDensity]
        rw [hz]
        simp only [eta, mul_zero, sub_zero]
        exact le_mul_of_one_le_left (show 0 ≤ bolNorm beta0 delta from bot_le)
          (show 1 ≤ F from le_add_right le_rfl)
      · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        apply (bolNorm_freeTransport_le (betaTime := eta s) (betaInitial := beta0)
          hcover hc hspos hs.2 (by dsimp [eta]; ring_nf; exact le_rfl) delta).trans
        exact mul_le_mul' (le_add_left le_rfl) le_rfl
    calc
      _ ≤ F * bolNorm beta0 delta := htransport
      _ ≤ F * (ENNReal.ofReal ‖h‖ * G) := mul_le_mul' le_rfl (initialModulus h hh)
      _ = _ := by ring
  have hvolterra (s : ℝ) (hs : s ∈ Icc 0 T) :
      (U s).toReal ≤ ‖h‖ * (F*G).toReal + K.toReal *
        ∫ u in (0 : ℝ)..s, (s-u)^(-1/2 : ℝ)*(U u).toReal := by
    have hdecay : ∀ u ∈ Ioo 0 s, eta s-eta u ≤ -(c*(s-u)) := by
      intro u _hu
      dsimp only [eta]
      ring_nf
      exact le_rfl
    have hext := mild.bolNorm_spatialDensityIncrement_volterra
      hq heta hspatial hchar hcover hc source s hs
      (hbase.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 hc.le) beta0)) hdecay h
    simp only [← neg_div] at hext
    have hbound : U s ≤ ENNReal.ofReal ‖h‖ * (F*G) +
        ∫⁻ u in Ioc 0 s, K * ENNReal.ofReal ((s-u)^(-1/2 : ℝ)) * U u :=
      hext.trans (add_le_add (hfree s hs) le_rfl)
    have hreal := toReal_le_add_halfSingularIntegral_of_ennreal_le
      hK hU hs (htime s hs) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFG) hbound
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg h)] using hreal
  have hcomparison := le_two_mul_exp_of_nonneg_bounded_halfSingularVolterra
    hT.le (mul_nonneg (norm_nonneg h) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    hmeas (fun s hs => (hpre s hs).2.2) hvolterra t ht
  have huniform : (U t).toReal ≤ ‖h‖ *
      (2*(F*G).toReal*Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T)) := by
    calc
      _ ≤ 2*(‖h‖*(F*G).toReal)*Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*t) := hcomparison
      _ ≤ 2*(‖h‖*(F*G).toReal)*Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _))
      _ = _ := by ring
  change U t ≤ ENNReal.ofReal ‖h‖ * ENNReal.ofReal
    (2*(F*G).toReal*Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T)) ∧ U t ≠ ⊤
  refine ⟨?_, hU t ht⟩
  rw [← ENNReal.ofReal_toReal (hU t ht)]
  simpa only [ENNReal.ofReal_mul (norm_nonneg h)] using ENNReal.ofReal_le_ofReal huniform

end

end Boltzmann.Kinetic
