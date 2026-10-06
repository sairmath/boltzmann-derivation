module

public import Boltzmann.Estimates.DensityDifferenceDuhamelSummation
public import Boltzmann.Estimates.WeightedBolTimeKernel
public import Boltzmann.Estimates.WeightedLatticeDyadic
public import Boltzmann.Estimates.WeightedLatticeLimit
public import Boltzmann.Estimates.FreeTransportBolNorm
public import Boltzmann.Estimates.ENNHalfSingularConversion

/-!
# Finite ordinary Bol norm of a specified Gaussian mild density

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the literal norm (1.15) and the density proof of (A.5).
The specified density is compared with the actual vacuum mild solution.
The local comparison retains the true collision integrals and their
already-proved time integrabilities. Positive lattice localization gives
finite preliminary sums from the actual pointwise Gaussian cap, not from
an assumed finite ordinary norm. Genuine local time regularity precedes
Tonelli and real half-singular conversion. A uniform-in-scale comparison
then removes the lattice weights exactly. The SAME decreasing Gaussian
schedule is used throughout; no extra Gaussian reserve is spent.

This is a generic implication for a specified actual mild density. It
constructs no new density, assumes no desired norm evolution, and does
not identify a fixed point with another solution or assert a gradient
bound. No velocity continuity or derivative continuity is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

private theorem vacuum_mild (d : ℕ) (T : ℝ) :
    IntervalMildBoltzmannSolution T (fun _ : PhasePoint d => 0) (fun _ _ => 0) := by
  have hfinite : IntervalCollisionIntegralsFinite T (fun (_ : ℝ) (_ : PhasePoint d) => 0) := by
    intro s hs z
    constructor <;> simp [collisionGain, collisionLoss, collisionGainIntegrand, collisionLossIntegrand]
  have hoperator (s : ℝ) (z : PhasePoint d) :
      intervalCollisionOperator T (fun _ _ => 0) hfinite s z = 0 := by
    simp [intervalCollisionOperator, collisionOperator, collisionGain, collisionLoss,
      collisionGainIntegrand, collisionLossIntegrand]
  refine ⟨hfinite, rfl, ?_, ?_⟩
  · intro t ht z
    have heq : intervalDuhamelIntegrand T (fun _ _ => 0) hfinite t z =
        (fun _ : ℝ => (0 : ℝ)) := by
      funext s
      exact hoperator s (freeTransport (s-t) z)
    rw [heq]
    exact intervalIntegrable_const
  · intro t ht z
    simp [intervalDuhamelIntegrand, hoperator, transportDensity]

private theorem measurable_local_density_of_continuity
    {d : ℕ} {T : ℝ} {eta : ℝ → ℝ} {q : TimeDependentDensity d}
    (heta : ContinuousOn eta (Icc 0 T))
    (hfinite : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d, q s z ≠ ⊤)
    (hspace : ∀ s ∈ Icc 0 T, ∀ v : Velocity d,
      Continuous (fun x : Position d => (q s (x,v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ => (q s (freeTransport s w)).toReal) (Icc 0 T))
    (k : Fin d → ℤ) :
    Measurable (fun s : {s : ℝ // s ∈ Icc 0 T} => bolLocalSup (eta s.1) (q s.1) k) := by
  have h := (lowerSemicontinuous_bolLocalSup_densityDifference_on_interval
    (f := q) (g := fun _ _ => 0) heta hspace
    (fun _ _ _ => continuous_const) hchar (fun _ => continuous_const.continuousOn) k).measurable
  change Measurable (fun s : {s : ℝ // s ∈ Icc 0 T} => bolLocalSup (eta s.1)
    (fun z : PhasePoint d => ENNReal.ofReal |(q s.1 z).toReal - (0 : ℝ≥0∞).toReal|) k) at h
  have heq (s : {s : ℝ // s ∈ Icc 0 T}) :
      (fun z : PhasePoint d => ENNReal.ofReal |(q s.1 z).toReal - (0 : ℝ≥0∞).toReal|) = q s.1 := by
    funext z
    simp [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfinite s.1 s.2 z)]
  simpa only [heq] using h

/-- Actual positive-scale ordinary-cell Volterra comparison. The extended
norms may be infinite; no time-norm finiteness or desired inequality is
an input. The zero-scale case is also a valid extended comparison. -/
theorem IntervalMildBoltzmannSolution.weighted_bolLocalSup_volterra_of_gaussian
    {d : ℕ} {T b c beta0 A lambda : ℝ}
    {initial : NonnegativePhaseDensity d} {q : TimeDependentDensity d}
    (solution : IntervalMildBoltzmannSolution T initial q)
    (hT : 0 < T) (hc : 0 < c) (hbase : b ≤ beta0-c*T)
    (hcover : LatticeBallsCover d) (hlambda : 0 ≤ lambda) (hlambdaone : lambda ≤ 1)
    (hq : ∀ s ∈ Icc 0 T, Measurable (q s))
    (hspace : ∀ s ∈ Icc 0 T, ∀ v : Velocity d,
      Continuous (fun x : Position d => (q s (x,v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ => (q s (freeTransport s w)).toReal) (Icc 0 T))
    (source : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(beta0-c*s)*‖z.2‖^2))) :
    let theta := c/(8*T)
    let F := 1 + ENNReal.ofReal (Real.exp theta) * dyadicBolLocalizationCoefficient theta d
    let K := 4 * collisionLocalizationMass b d * ENNReal.ofReal A *
      ENNReal.ofReal ((2/Real.sqrt c)*Real.exp theta) * weightedLatticeDyadicCoefficient theta d
    let S := fun s : ℝ => ∑' k : Fin d → ℤ,
      ENNReal.ofReal (latticeExponentialWeight lambda k) * bolLocalSup (beta0-c*s) (q s) k
    ∀ t ∈ Icc 0 T, S t ≤ F * bolNorm beta0 initial +
      ∫⁻ s in Ioc 0 t, K * ENNReal.ofReal ((t-s)^(-1/2 : ℝ)) * S s := by
  dsimp only
  let eta : ℝ → ℝ := fun s => beta0-c*s
  let W : (Fin d → ℤ) → ℝ≥0∞ := fun k => ENNReal.ofReal (latticeExponentialWeight lambda k)
  let S : ℝ → ℝ≥0∞ := fun s => ∑' k, W k * bolLocalSup (eta s) (q s) k
  let F := 1 + ENNReal.ofReal (Real.exp (c/(8*T))) * dyadicBolLocalizationCoefficient (c/(8*T)) d
  let K := 4 * collisionLocalizationMass b d * ENNReal.ofReal A *
    ENNReal.ofReal ((2/Real.sqrt c)*Real.exp (c/(8*T))) * weightedLatticeDyadicCoefficient (c/(8*T)) d
  have heta : ContinuousOn eta (Icc 0 T) := by dsimp [eta]; fun_prop
  have hfinite (s : ℝ) (hs : s ∈ Icc 0 T) (z : PhasePoint d) : q s z ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (source s hs z)
  have hdelta (s : ℝ) (hs : s ∈ Icc 0 T) :
      (fun z : PhasePoint d => ENNReal.ofReal |(q s z).toReal - (0 : ℝ≥0∞).toReal|) = q s := by
    funext z
    simp [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfinite s hs z)]
  have hW (k : Fin d → ℤ) : W k ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlambda)
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  have hlocalm := measurable_local_density_of_continuity heta hfinite hspace hchar
  intro t ht
  let P : (Fin d → ℤ) → ℝ → ℝ≥0∞ := fun k s =>
    4 * collisionLocalizationMass b d * ENNReal.ofReal A *
      ENNReal.ofReal ((2/Real.sqrt (c*(t-s)))*Real.exp (c/(8*T))) *
        ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c/(8*T))*((2 : ℝ)^n)^2)) *
          ∑' j : {j : Fin d → ℤ // ‖latticePosition j-latticePosition k‖ ≤ (2 : ℝ)^n+2*((d : ℝ)+1)},
            bolLocalSup (eta s) (q s) j.1
  have hPm (k : Fin d → ℤ) : AEMeasurable (P k) (volume.restrict (Ioc 0 t)) := by
    have hm : Measurable (fun s : {s : ℝ // s ∈ Icc 0 T} => P k s.1) := by
      dsimp only [P]
      apply Measurable.mul
      · fun_prop
      · apply Measurable.tsum
        intro n
        exact measurable_const.mul (Measurable.tsum (fun j => hlocalm j.1))
    exact (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hm).mono_measure
      (Measure.restrict_mono
        (show Ioc 0 t ⊆ Icc 0 T from fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩) le_rfl)
  have hstatic (s : ℝ) (hs : s ∈ Ioo 0 t) :
      (∑' k, W k * P k s) ≤ K * ENNReal.ofReal ((t-s)^(-1/2 : ℝ)) * S s := by
    let L := bolLocalSup (eta s) (q s)
    let G : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (-(c/(8*T))*((2 : ℝ)^n)^2))
    let C := 4 * collisionLocalizationMass b d * ENNReal.ofReal A *
      ENNReal.ofReal ((2/Real.sqrt (c*(t-s)))*Real.exp (c/(8*T)))
    let N : ℕ → (Fin d → ℤ) → ℝ≥0∞ := fun n k =>
      ∑' j : {j : Fin d → ℤ // ‖latticePosition j-latticePosition k‖ ≤ (2 : ℝ)^n+2*((d : ℝ)+1)}, L j.1
    have hsum : (∑' k, W k * P k s) = C *
        (∑' n : ℕ, G n * ∑' k, W k *
          ∑' j : {j : Fin d → ℤ // ‖latticePosition j-latticePosition k‖ ≤ (2 : ℝ)^n+2*((d : ℝ)+1)}, L j.1) := by
      change (∑' k, W k * (C * ∑' n, G n * N n k)) =
        C * (∑' n, G n * ∑' k, W k * N n k)
      calc
        _ = ∑' k, C * (W k * ∑' n, G n * N n k) :=
          tsum_congr (fun k => mul_left_comm (W k) C _)
        _ = C * (∑' k, W k * ∑' n, G n * N n k) := ENNReal.tsum_mul_left
        _ = C * (∑' k, ∑' n, W k * (G n * N n k)) := by
          congr 1
          exact tsum_congr (fun _ => ENNReal.tsum_mul_left.symm)
        _ = C * (∑' n, ∑' k, W k * (G n * N n k)) := by rw [ENNReal.tsum_comm]
        _ = _ := by
          congr 1
          apply tsum_congr
          intro n
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr (fun k => mul_left_comm (W k) (G n) (N n k))
    rw [hsum]
    calc
      _ ≤ C * (weightedLatticeDyadicCoefficient (c/(8*T)) d * S s) :=
        mul_le_mul' le_rfl (tsum_dyadic_latticeExponentialWeight_neighborhood_le
          (div_pos hc (by positivity)) hlambda hlambdaone L)
      _ = _ := by
        dsimp only [C, K]
        rw [collisionLocalization_timeFactor_eq_rpow hc.le (sub_pos.mpr hs.2) T,
          ENNReal.ofReal_mul (by positivity)]
        simp only [neg_div]
        ring
  have hintegral : (∑' k, W k * ∫⁻ s in Ioc 0 t, P k s) ≤
      ∫⁻ s in Ioc 0 t, K * ENNReal.ofReal ((t-s)^(-1/2 : ℝ)) * S s := by
    simp_rw [← lintegral_const_mul' (W _) _ ENNReal.ofReal_ne_top]
    rw [← lintegral_tsum (f := fun k s => W k * P k s)
      (fun k => measurable_const.aemeasurable.mul (hPm k))]
    apply lintegral_mono_ae
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    exact hstatic s hs
  have hiFinite (z : PhasePoint d) : initial z ≠ ⊤ := by
    rw [← solution.initial_eq]
    exact hfinite 0 ⟨le_rfl, hT.le⟩ z
  have hidelta : (fun z : PhasePoint d => ENNReal.ofReal |(initial z).toReal - (0 : ℝ≥0∞).toReal|) = initial := by
    funext z
    simp [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hiFinite z)]
  have hlocal (k : Fin d → ℤ) : bolLocalSup (eta t) (q t) k ≤
      bolLocalSup (eta t) (transportDensity t initial) k + ∫⁻ s in Ioc 0 t, P k s := by
    have h := solution.bolLocalSup_densityDifference_le_dyadic (vacuum_mild d T)
      (eta := eta) (betaBase := b) (C := ENNReal.ofReal A)
      hq (fun _ _ => measurable_const) hcover hc source
      (fun _ _ _ => bot_le) t ht (hbase.trans
        (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hc.le) beta0))
      (fun _ _ => by dsimp [eta]; ring_nf; exact le_rfl) k
    rw [hdelta t ht, hidelta] at h
    apply h.trans
    apply add_le_add le_rfl
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
    dsimp only [densityDifferenceDuhamelDyadicMajorant]
    rw [hdelta s ⟨hs.1.le, hs.2.trans ht.2⟩]
  have hfree : (∑' k, W k * bolLocalSup (eta t) (transportDensity t initial) k) ≤
      F * bolNorm beta0 initial := by
    apply (ENNReal.tsum_le_tsum (fun k =>
      (mul_le_mul' (hW k) le_rfl).trans_eq (one_mul _))).trans
    change bolNorm (eta t) (transportDensity t initial) ≤ F * bolNorm beta0 initial
    by_cases htzero : t = 0
    · subst t
      have hz : transportDensity 0 initial = initial := by funext z; simp [transportDensity]
      rw [hz]
      simp only [eta, mul_zero, sub_zero]
      exact le_mul_of_one_le_left (show 0 ≤ bolNorm beta0 initial from bot_le)
        (show 1 ≤ F from le_add_right le_rfl)
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htzero)
      apply (bolNorm_freeTransport_le (betaTime := eta t) (betaInitial := beta0)
        hcover hc htpos ht.2
        (by dsimp [eta]; ring_nf; exact le_rfl) initial).trans
      exact mul_le_mul' (le_add_left le_rfl) le_rfl
  change S t ≤ F * bolNorm beta0 initial + _
  calc
    _ ≤ ∑' k, W k * (bolLocalSup (eta t) (transportDensity t initial) k + ∫⁻ s in Ioc 0 t, P k s) :=
      ENNReal.tsum_le_tsum (fun k => mul_le_mul' le_rfl (hlocal k))
    _ = (∑' k, W k * bolLocalSup (eta t) (transportDensity t initial) k) +
        ∑' k, W k * ∫⁻ s in Ioc 0 t, P k s := by
      simp only [mul_add, ENNReal.tsum_add]
    _ ≤ _ := add_le_add hfree hintegral

/-- A finite INITIAL ordinary norm and an actual same-schedule Gaussian
mild density give one finite ordinary-norm bound on the full closed time
interval. No evolving ordinary-norm finiteness, time-integrability or
Volterra premise is assumed. The auxiliary lattice scale disappears. -/
theorem IntervalMildBoltzmannSolution.bolNorm_uniformly_bounded_of_initial_finite_gaussian
    {d : ℕ} {T b c beta0 A : ℝ}
    {initial : NonnegativePhaseDensity d} {q : TimeDependentDensity d}
    (solution : IntervalMildBoltzmannSolution T initial q)
    (hT : 0 < T) (hb : 0 < b) (hc : 0 < c) (hbase : b ≤ beta0-c*T)
    (hcover : LatticeBallsCover d)
    (hq : ∀ s ∈ Icc 0 T, Measurable (q s))
    (hspace : ∀ s ∈ Icc 0 T, ∀ v : Velocity d,
      Continuous (fun x : Position d => (q s (x,v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ => (q s (freeTransport s w)).toReal) (Icc 0 T))
    (source : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(beta0-c*s)*‖z.2‖^2)))
    (hinitial : bolNorm beta0 initial ≠ ⊤) :
    let theta := c/(8*T)
    let F := 1 + ENNReal.ofReal (Real.exp theta) * dyadicBolLocalizationCoefficient theta d
    let K := 4 * collisionLocalizationMass b d * ENNReal.ofReal A *
      ENNReal.ofReal ((2/Real.sqrt c)*Real.exp theta) * weightedLatticeDyadicCoefficient theta d
    ∀ t ∈ Icc 0 T,
      bolNorm (beta0-c*t) (q t) ≤
        ENNReal.ofReal (2 * (F * bolNorm beta0 initial).toReal *
          Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T)) ∧
      bolNorm (beta0-c*t) (q t) ≠ ⊤ := by
  dsimp only
  let eta : ℝ → ℝ := fun s => beta0-c*s
  let F := 1 + ENNReal.ofReal (Real.exp (c/(8*T))) * dyadicBolLocalizationCoefficient (c/(8*T)) d
  let K := 4 * collisionLocalizationMass b d * ENNReal.ofReal A *
    ENNReal.ofReal ((2/Real.sqrt c)*Real.exp (c/(8*T))) * weightedLatticeDyadicCoefficient (c/(8*T)) d
  let B := F * bolNorm beta0 initial
  let M := ENNReal.ofReal (2 * B.toReal * Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T))
  have htheta : 0 < c/(8*T) := div_pos hc (by positivity)
  have hF : F ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨by norm_num, freeTransport_bolNorm_coefficient_ne_top hc hT⟩
  have hK : K ≠ ⊤ := by
    dsimp only [K]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) (collisionLocalizationMass_ne_top hb))
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (weightedLatticeDyadicCoefficient_ne_top htheta d)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top hF hinitial
  have heta : ContinuousOn eta (Icc 0 T) := by dsimp [eta]; fun_prop
  have hfinite (s : ℝ) (hs : s ∈ Icc 0 T) (z : PhasePoint d) : q s z ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (source s hs z)
  have hlocalm := measurable_local_density_of_continuity heta hfinite hspace hchar
  have hscaled (lambda : ℝ) (hlambda : 0 < lambda) (hlambdaone : lambda ≤ 1)
      (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        bolLocalSup (eta t) (q t) k) ≤ M := by
    let S : ℝ → ℝ≥0∞ := fun s => ∑' k : Fin d → ℤ,
      ENNReal.ofReal (latticeExponentialWeight lambda k) * bolLocalSup (eta s) (q s) k
    let P : ℝ≥0∞ := (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k)) *
      ENNReal.ofReal A
    have hP : P ≠ ⊤ := ENNReal.mul_ne_top
      (summable_latticeExponentialWeight hlambda d).tsum_ofReal_ne_top ENNReal.ofReal_ne_top
    have hbound (s : ℝ) (hs : s ∈ Icc 0 T) : S s ≤ P :=
      tsum_latticeExponentialWeight_mul_bolLocalSup_le_of_pointwise_gaussian
        (le_refl (eta s)) lambda (source s hs)
    have hS : ∀ s ∈ Icc 0 T, S s ≠ ⊤ := fun s hs => ne_top_of_le_ne_top hP (hbound s hs)
    have hmeas : Measurable (fun s : {s : ℝ // s ∈ Icc 0 T} => S s.1) :=
      Measurable.tsum (fun k => measurable_const.mul (hlocalm k))
    have hreal : Measurable (fun s : {s : ℝ // s ∈ Icc 0 T} => (S s.1).toReal) :=
      ENNReal.measurable_toReal.comp hmeas
    have hae : AEStronglyMeasurable (fun s : ℝ => (S s).toReal) (volume.restrict (Icc 0 T)) :=
      (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hreal).aestronglyMeasurable
    have htime (u : ℝ) (hu : u ∈ Icc 0 T) : IntervalIntegrable
        (fun s : ℝ => (u-s)^(-1/2 : ℝ) * (S s).toReal) volume 0 u :=
      intervalIntegrable_halfSingularKernel_weightedBol_of_pointwise_gaussian
        hlambda source hreal hu
    have hvolterra (u : ℝ) (hu : u ∈ Icc 0 T) :
        (S u).toReal ≤ B.toReal + K.toReal *
          ∫ s in (0 : ℝ)..u, (u-s)^(-1/2 : ℝ) * (S s).toReal := by
      have hext := solution.weighted_bolLocalSup_volterra_of_gaussian
        hT hc hbase hcover hlambda.le hlambdaone hq hspace hchar source u hu
      exact toReal_le_add_halfSingularIntegral_of_ennreal_le hK hS hu (htime u hu) hB hext
    have hcomparison := le_two_mul_exp_of_nonneg_bounded_halfSingularVolterra
      hT.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hae
      (fun s hs => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hP (hbound s hs)⟩)
      hvolterra t ht
    calc
      _ = ENNReal.ofReal (S t).toReal := (ENNReal.ofReal_toReal (hS t ht)).symm
      _ ≤ ENNReal.ofReal (2 * B.toReal * Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*t)) :=
        ENNReal.ofReal_le_ofReal hcomparison
      _ ≤ M := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _))
  intro t ht
  have hnorm : bolNorm (eta t) (q t) ≤ M := by
    unfold bolNorm
    rw [← iSup_tsum_latticeExponentialWeight_reciprocal_mul (bolLocalSup (eta t) (q t))]
    apply iSup_le
    intro n
    apply hscaled (1/((n : ℝ)+1)) (by positivity) _ t ht
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact ⟨hnorm, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnorm⟩

end

end Boltzmann.Kinetic
