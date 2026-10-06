module

public import Boltzmann.Estimates.PhysicalFrozenGainLossGaussianDerivativeBound
public import Boltzmann.Estimates.PhysicalFrozenGainLossGaussianStability
public import Boltzmann.Estimates.PhysicalCollisionDerivativeDifference
public import Boltzmann.Estimates.FrozenGainLossDerivativeStability
public import Boltzmann.Estimates.GaussianCubicTimeIntegral

/-!
# Actual same-initial physical derivative comparison under one schedule

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the separate physical gain/loss formula and differentiation
following (A.10). Both input densities have genuine spatial derivatives
only at admitted times. No derivative or velocity continuity is assumed.

The actual physical coefficient and derivative integrals first acquire
their own genuine time L1 from joint measurability and a fixed positive
base Gaussian. Separate physical theorems give both true output
derivatives. Only then is the exact retained-tail scalar comparison used.
The full original positive kernel and unnormalized sphere are unchanged.

A single varying Gaussian schedule is retained in the incoming gain
factor; weakening the partner moment to the fixed base spends no new
iteration reserve. The density-error terms retain both the initial
quadratic duration and the cubic time integral. This is an actual
one-step comparison with explicit finite numerical time coefficients,
not derivative Cauchy convergence, differentiability
of the current density or limit, or an ordinary Bol-norm theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal Interval
open intervalIntegral

noncomputable section

variable {d : ℕ}

private theorem gaussian_mono_weight {b eta : ℝ} (h : b ≤ eta) (v : Velocity d) :
    Real.exp (-eta * ‖v‖ ^ 2) ≤ Real.exp (-b * ‖v‖ ^ 2) := by
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg ‖v‖]

private theorem gain_and_derivative_with_base
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    {A B b eta : ℝ} (hq : Measurable q) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hbe : b ≤ eta)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-eta * ‖z.2‖ ^ 2)))
    (hD : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (q (y,z.2)).toReal) (D z) z.1)
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-eta * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
    let K := ∫ p : Velocity d × CollisionNormal d,
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2) ∂μ
    (collisionGain q x v).toReal ≤ (A ^ 2 * Real.exp (-eta * ‖v‖ ^ 2)) * K ∧
      ‖∫ p : Velocity d × CollisionNormal d,
        collisionGainSpatialDerivativeIntegrand q D x v p.1 p.2 ∂μ‖ ≤
          (2 * A * B * Real.exp (-eta * ‖v‖ ^ 2)) * K := by
  intro μ K
  have sourceBase (z : PhasePoint d) :
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) :=
    (source z).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (gaussian_mono_weight hbe z.2)))
  have derivativeBase (z : PhasePoint d) : ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2) :=
    (derivativeBound z).trans (mul_le_mul_of_nonneg_left (gaussian_mono_weight hbe z.2) hB)
  have finite := collisionIntegralsFinite_of_pointwise_gaussian A hb x (fun u => sourceBase (x,u)) v
  have hi := integrable_collisionGainRealIntegrand hq finite
  have hdi := (hasFDerivAt_collisionGain_of_gaussian_spatial_derivative
    hq hb hA hB sourceBase hD derivativeBase x v).2.2.1
  constructor
  · rw [(collisionGain_toReal_eq_iteratedIntegral hq finite).trans (integral_prod _ hi).symm]
    change _ ≤ (A ^ 2 * Real.exp (-eta * ‖v‖ ^ 2)) * ∫ p, _ ∂μ
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_mono hi ((integrable_collisionKernel_mul_gaussian hb v).const_mul _)
    intro p
    have he := collisionGainIntegrand_le_gaussian A eta x (fun u => source (x,u)) v p.1 p.2
    have htop : (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-eta * ‖v‖ ^ 2))) *
        (collisionKernelENNReal v p.1 p.2 * ENNReal.ofReal (Real.exp (-eta * ‖p.1‖ ^ 2))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hr := ENNReal.toReal_mono htop he
    simp only [collisionGainIntegrand_toReal, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      collisionKernelENNReal, ENNReal.toReal_ofReal (collisionKernel_nonneg _ _ _)] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (gaussian_mono_weight hbe p.1) (collisionKernel_nonneg _ _ _))
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)))
  · calc
      _ ≤ ∫ p : Velocity d × CollisionNormal d,
          (2 * A * B * Real.exp (-eta * ‖v‖ ^ 2)) *
            (collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)) ∂μ := by
        apply MeasureTheory.norm_integral_le_of_norm_le
          ((integrable_collisionKernel_mul_gaussian hb v).const_mul _)
        exact Eventually.of_forall fun p =>
          (norm_collisionGainSpatialDerivativeIntegrand_le_gaussian
            hA hB source derivativeBound x v p.1 p.2).trans
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (gaussian_mono_weight hbe p.1) (collisionKernel_nonneg _ _ _))
              (by positivity))
      _ = _ := MeasureTheory.integral_const_mul _ _

private theorem time_integrable_of_measurable_norm_bound
    {F : ℝ → Position d →L[ℝ] ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hF : Measurable F) (hbound : ∀ s ∈ Icc 0 t, ‖F s‖ ≤ M) :
    IntervalIntegrable F volume 0 t := by
  apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => M) volume 0 t).mono_fun'
    hF.aestronglyMeasurable
  rw [uIoc_of_le ht]
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun s hs => hbound s ⟨hs.1.le, hs.2⟩)

private theorem weighted_gaussian_of_gap
    {y M beta eta c r n : ℝ} (hM : 0 ≤ M) (hn : 0 ≤ n)
    (hgap : c * r ≤ eta - beta) (hy : y ≤ M * Real.exp (-eta * n)) :
    Real.exp (beta * n) * y ≤ M * Real.exp (-(c * r) * n) := by
  calc
    _ ≤ Real.exp (beta * n) * (M * Real.exp (-eta * n)) :=
      mul_le_mul_of_nonneg_left hy (Real.exp_nonneg _)
    _ = M * Real.exp ((beta-eta) * n) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hn)) hM

private theorem collisionMoment_mono_weight
    {b eta : ℝ} (hb : 0 < b) (hbe : b ≤ eta) (v : Velocity d) :
    (∫ p : Velocity d × CollisionNormal d,
      collisionKernel v p.1 p.2 * Real.exp (-eta * ‖p.1‖ ^ 2)
        ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) ≤
      ∫ p : Velocity d × CollisionNormal d,
        collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) := by
  apply MeasureTheory.integral_mono (integrable_collisionKernel_mul_gaussian (hb.trans_le hbe) v)
    (integrable_collisionKernel_mul_gaussian hb v)
  intro p
  exact mul_le_mul_of_nonneg_left (gaussian_mono_weight hbe p.1) (collisionKernel_nonneg _ _ _)

private theorem coefficient_data
    {f : TimeDependentDensity d} {D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ}
    {beta : ℝ → ℝ} {A B b t : ℝ}
    (hf : Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2))
    (hDm : Measurable (fun p : ℝ × PhasePoint d => D p.1 p.2))
    (ht : 0 ≤ t) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbase : ∀ s ∈ Icc 0 t, b ≤ beta s)
    (source : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta s * ‖z.2‖ ^ 2)))
    (hD : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (f s (y,z.2)).toReal) (D s z) z.1)
    (Dcap : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      ‖D s z‖ ≤ B * Real.exp (-beta s * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
    let X := fun s : ℝ => x + (s-t) • v
    let N := fun s => (collisionLossFrequency (f s) (X s) v).toReal
    let G := fun s => (collisionGain (f s) (X s) v).toReal
    let DN := fun s => ∫ p : Velocity d × CollisionNormal d,
      collisionLossFrequencySpatialDerivativeIntegrand (D s) (X s) v p.1 p.2 ∂μ
    let DG := fun s => ∫ p : Velocity d × CollisionNormal d,
      collisionGainSpatialDerivativeIntegrand (f s) (D s) (X s) v p.1 p.2 ∂μ
    let K := ∫ p : Velocity d × CollisionNormal d,
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2) ∂μ
    IntervalIntegrable N volume 0 t ∧ IntervalIntegrable G volume 0 t ∧
      IntervalIntegrable DN volume 0 t ∧ IntervalIntegrable DG volume 0 t ∧
      (∀ s ∈ Icc 0 t,
        G s ≤ (A ^ 2 * Real.exp (-beta s * ‖v‖ ^ 2)) * K ∧
        ‖DG s‖ ≤ (2 * A * B * Real.exp (-beta s * ‖v‖ ^ 2)) * K) ∧
      (∀ s ∈ Icc 0 t, ‖DN s‖ ≤ B * K) := by
  intro μ X N G DN DG K
  have sourceBase (s : ℝ) (hs : s ∈ Icc 0 t) (z : PhasePoint d) :
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) :=
    (source s hs z).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (gaussian_mono_weight (hbase s hs) z.2)))
  have derivativeBase (s : ℝ) (hs : s ∈ Icc 0 t) (z : PhasePoint d) :
      ‖D s z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2) :=
    (Dcap s hs z).trans
      (mul_le_mul_of_nonneg_left (gaussian_mono_weight (hbase s hs) z.2) hB)
  obtain ⟨_, hNi, hGi, _⟩ :=
    physicalFrozenGainLossCoefficients_intervalIntegrable_of_pointwise_gaussian
      (d := d) (f := f) (A := A) (b := b) (t := t) hf ht hb sourceBase (x,v)
  change IntervalIntegrable N volume 0 t at hNi
  change IntervalIntegrable G volume 0 t at hGi
  have hmap : Measurable (fun s : ℝ => (s, (X s, v))) := by
    dsimp only [X]
    fun_prop
  have hDNm0 := measurable_collisionLossFrequencySpatialDerivativeIntegral_with_parameter
    (d := d) (α := ℝ) (D := D) hDm
  have hDGm0 := measurable_collisionGainSpatialDerivativeIntegral_with_parameter
    (d := d) (α := ℝ) (q := f) (D := D) hf hDm
  have hDNm1 := hDNm0.comp hmap
  have hDGm1 := hDGm0.comp hmap
  have hDNm : Measurable DN := hDNm1
  have hDGm : Measurable DG := hDGm1
  have hDNbound (s : ℝ) (hs : s ∈ Icc 0 t) : ‖DN s‖ ≤ B * K :=
    (hasFDerivAt_collisionLossFrequency_and_norm_le_of_gaussian_spatial_derivative
      (d := d) (q := f s) (D := D s) (A := A) (B := B) (b := b)
      (hf.comp measurable_prodMk_left) hb (sourceBase s hs) (hD s hs)
      (derivativeBase s hs) (X s) v).2
  have hDGbound (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖DG s‖ ≤ (2 * A * B * Real.exp (-b * ‖v‖ ^ 2)) * K :=
    (hasFDerivAt_collisionGain_and_norm_le_of_gaussian_spatial_derivative
      (d := d) (q := f s) (D := D s) (A := A) (B := B) (b := b)
      (hf.comp measurable_prodMk_left) hb hA hB (sourceBase s hs) (hD s hs)
      (derivativeBase s hs) (X s) v).2
  refine ⟨hNi, hGi, time_integrable_of_measurable_norm_bound ht hDNm hDNbound,
    time_integrable_of_measurable_norm_bound ht hDGm hDGbound, ?_, hDNbound⟩
  intro s hs
  exact gain_and_derivative_with_base
    (hf.comp measurable_prodMk_left) hb hA hB
    (hbase s hs) (source s hs) (hD s hs) (Dcap s hs) (X s) v

/-- Actual same-initial physical steps have genuine derivatives obeying
the exact retained-tail comparison. Every coefficient time L1 fact and
both physical derivatives are derived from the density data. The proof
retains the literal moments before applying their five genuine numerical
estimates, including both quadratic and cubic derivative-tail terms. -/
theorem exists_hasFDerivAt_physicalFrozenGainLossStep_difference_of_gaussian_schedule
    {initial : NonnegativePhaseDensity d} {f g : TimeDependentDensity d}
    {D E : ℝ → PhasePoint d → Position d →L[ℝ] ℝ}
    {beta : ℝ → ℝ} {A B A0 B0 Delta Gamma b c t : ℝ}
    (hf : Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2))
    (hg : Measurable (fun p : ℝ × PhasePoint d => g p.1 p.2))
    (hDm : Measurable (fun p : ℝ × PhasePoint d => D p.1 p.2))
    (hEm : Measurable (fun p : ℝ × PhasePoint d => E p.1 p.2))
    (ht : 0 ≤ t) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0)
    (hDelta : 0 ≤ Delta) (hGamma : 0 ≤ Gamma)
    (hbase : ∀ s ∈ Icc 0 t, b ≤ beta s)
    (hgap : ∀ s ∈ Icc 0 t, c * (t-s) ≤ beta s - beta t)
    (sourceF : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta s * ‖z.2‖ ^ 2)))
    (sourceG : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      g s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta s * ‖z.2‖ ^ 2)))
    (hD : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (f s (y,z.2)).toReal) (D s z) z.1)
    (hE : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (g s (y,z.2)).toReal) (E s z) z.1)
    (Dcap : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      ‖D s z‖ ≤ B * Real.exp (-beta s * ‖z.2‖ ^ 2))
    (Ecap : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      ‖E s z‖ ≤ B * Real.exp (-beta s * ‖z.2‖ ^ 2))
    (difference : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      |(f s z).toReal - (g s z).toReal| ≤ Delta * Real.exp (-beta s * ‖z.2‖ ^ 2))
    (Ddifference : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      ‖D s z - E s z‖ ≤ Gamma * Real.exp (-beta s * ‖z.2‖ ^ 2))
    (initialBound : ∀ z : PhasePoint d,
      initial z ≤ ENNReal.ofReal A0 * ENNReal.ofReal (Real.exp (-beta 0 * ‖z.2‖ ^ 2)))
    (x : Position d) (v : Velocity d) {Di : Position d →L[ℝ] ℝ}
    (hi : HasFDerivAt (fun y : Position d => (initial (y,v)).toReal) Di (x + (-t) • v))
    (hiBound : ‖Di‖ ≤ B0 * Real.exp (-beta 0 * ‖v‖ ^ 2)) :
    let H := (collisionLocalizationMass (b / 2) d).toReal
    let m := 1 + 2 / b
    let I := H * (Real.sqrt t / Real.sqrt c + m * t)
    let F := H * (2 * Real.sqrt t / Real.sqrt c + m * t)
    let P := H ^ 2 * (2 * t / c + m ^ 2 * t ^ 2)
    let Q0 := H ^ 2 * (2 * t / c + 2 * m ^ 2 * t ^ 2)
    let Q3 := t * (4 * H ^ 2 / c + 2 * H ^ 2 * m ^ 2 * t) *
      (H * (Real.sqrt t / Real.sqrt (c / 2) + m * t))
    ∃ Rf Rg : Position d →L[ℝ] ℝ,
      HasFDerivAt (fun y : Position d => physicalFrozenGainLossStepReal initial f t (y,v)) Rf x ∧
      HasFDerivAt (fun y : Position d => (physicalFrozenGainLossStep initial f t (y,v)).toReal) Rf x ∧
      HasFDerivAt (fun y : Position d => physicalFrozenGainLossStepReal initial g t (y,v)) Rg x ∧
      HasFDerivAt (fun y : Position d => (physicalFrozenGainLossStep initial g t (y,v)).toReal) Rg x ∧
      Real.exp (beta t * ‖v‖ ^ 2) * ‖Rf - Rg‖ ≤
        Gamma * (A0 * I + 2 * A * F + A ^ 2 * P) +
        Delta * (B0 * I + A0 * B * Q0 + 2 * B * F + 4 * A * B * P + A ^ 2 * B * Q3) := by
  intro Km m Ib Fb Pb Q0b Q3b
  let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
  let K := ∫ p : Velocity d × CollisionNormal d,
    collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2) ∂μ
  let psi := fun s : ℝ => Real.exp (-(c * (t-s)) * ‖v‖ ^ 2)
  let X := fun s : ℝ => x + (s-t) • v
  let N := fun s => (collisionLossFrequency (f s) (X s) v).toReal
  let M := fun s => (collisionLossFrequency (g s) (X s) v).toReal
  let G := fun s => (collisionGain (f s) (X s) v).toReal
  let H := fun s => (collisionGain (g s) (X s) v).toReal
  let DN := fun s => ∫ p : Velocity d × CollisionNormal d,
    collisionLossFrequencySpatialDerivativeIntegrand (D s) (X s) v p.1 p.2 ∂μ
  let DM := fun s => ∫ p : Velocity d × CollisionNormal d,
    collisionLossFrequencySpatialDerivativeIntegrand (E s) (X s) v p.1 p.2 ∂μ
  let DG := fun s => ∫ p : Velocity d × CollisionNormal d,
    collisionGainSpatialDerivativeIntegrand (f s) (D s) (X s) v p.1 p.2 ∂μ
  let DH := fun s => ∫ p : Velocity d × CollisionNormal d,
    collisionGainSpatialDerivativeIntegrand (g s) (E s) (X s) v p.1 p.2 ∂μ
  let En := fun s => Real.exp (-(∫ r in s..t, N r))
  let Em := fun s => Real.exp (-(∫ r in s..t, M r))
  let Jn := fun s => ∫ r in s..t, DN r
  let Jm := fun s => ∫ r in s..t, DM r
  let a := (initial (x + (-t) • v,v)).toReal
  let Rf := En 0 • Di - (En 0 * a) • Jn 0 +
    ∫ s in (0 : ℝ)..t, En s • DG s - (En s * G s) • Jn s
  let Rg := Em 0 • Di - (Em 0 * a) • Jm 0 +
    ∫ s in (0 : ℝ)..t, Em s • DH s - (Em s * H s) • Jm s
  let W := Real.exp (beta t * ‖v‖ ^ 2)
  have hK : 0 ≤ K := MeasureTheory.integral_nonneg fun p =>
    mul_nonneg (collisionKernel_nonneg _ _ _) (Real.exp_nonneg _)
  have hzero : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have baseF (s : ℝ) (hs : s ∈ Icc 0 t) (z : PhasePoint d) :
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) :=
    (sourceF s hs z).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (gaussian_mono_weight (hbase s hs) z.2)))
  have baseG (s : ℝ) (hs : s ∈ Icc 0 t) (z : PhasePoint d) :
      g s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) :=
    (sourceG s hs z).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (gaussian_mono_weight (hbase s hs) z.2)))
  have baseD (s : ℝ) (hs : s ∈ Icc 0 t) (z : PhasePoint d) :
      ‖D s z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2) :=
    (Dcap s hs z).trans
      (mul_le_mul_of_nonneg_left (gaussian_mono_weight (hbase s hs) z.2) hB)
  have baseE (s : ℝ) (hs : s ∈ Icc 0 t) (z : PhasePoint d) :
      ‖E s z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2) :=
    (Ecap s hs z).trans
      (mul_le_mul_of_nonneg_left (gaussian_mono_weight (hbase s hs) z.2) hB)
  obtain ⟨hNi, hGi, hDNi, hDGi, hsharpF, _⟩ :=
    coefficient_data hf hDm ht hb hA hB hbase sourceF hD Dcap x v
  obtain ⟨hMi, hHi, hDMi, hDHi, hsharpG, hDMbound⟩ :=
    coefficient_data hg hEm ht hb hA hB hbase sourceG hE Ecap x v
  have hRf := hasFDerivAt_physicalFrozenGainLossStep_of_gaussian_spatial_derivative
    (d := d) (t := t) (A := A) (B := B) (b := b) (initial := initial) (f := f) (D := D) (Di := Di)
    ht hb hA hB hf hDm baseF hD baseD x v hi
  have hRg := hasFDerivAt_physicalFrozenGainLossStep_of_gaussian_spatial_derivative
    (d := d) (t := t) (A := A) (B := B) (b := b) (initial := initial) (f := g) (D := E) (Di := Di)
    ht hb hA hB hg hEm baseG hE baseE x v hi
  change HasFDerivAt (fun y : Position d => physicalFrozenGainLossStepReal initial f t (y,v)) Rf x ∧
    HasFDerivAt (fun y : Position d => (physicalFrozenGainLossStep initial f t (y,v)).toReal) Rf x at hRf
  change HasFDerivAt (fun y : Position d => physicalFrozenGainLossStepReal initial g t (y,v)) Rg x ∧
    HasFDerivAt (fun y : Position d => (physicalFrozenGainLossStep initial g t (y,v)).toReal) Rg x at hRg
  have hweighted {y L : ℝ} (hL : 0 ≤ L) (s : ℝ) (hs : s ∈ Icc 0 t)
      (hy : y ≤ (L * Real.exp (-beta s * ‖v‖ ^ 2)) * K) :
      W * y ≤ L * (psi s * K) := by
    have hw := weighted_gaussian_of_gap (mul_nonneg hL hK) (sq_nonneg ‖v‖)
      (hgap s hs) (by nlinarith only [hy] : y ≤ (L * K) * Real.exp (-beta s * ‖v‖ ^ 2))
    dsimp only [W, psi]
    nlinarith only [hw]
  have hfreq (s : ℝ) (hs : s ∈ Icc 0 t) : |N s-M s| ≤ Delta*K := by
    have h := abs_collisionLossFrequency_toReal_sub_le_of_pointwise_gaussian_difference
      (q := f s) (r := g s) (A := A) (Delta := Delta) (b := beta s)
      (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) (hb.trans_le (hbase s hs))
      (sourceF s hs) (sourceG s hs) (difference s hs) (X s) v
    exact h.trans (mul_le_mul_of_nonneg_left (collisionMoment_mono_weight hb (hbase s hs) v) hDelta)
  have hDfreq (s : ℝ) (hs : s ∈ Icc 0 t) : ‖DN s-DM s‖ ≤ Gamma*K := by
    have h := norm_collisionLossFrequencySpatialDerivativeIntegral_sub_le_gaussian
      (q := f s) (r := g s) (D := D s) (E := E s) (A := A) (B := B) (Gamma := Gamma) (b := beta s)
      (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) (hb.trans_le (hbase s hs))
      (sourceF s hs) (sourceG s hs) (hD s hs) (hE s hs) (Dcap s hs) (Ecap s hs)
      (Ddifference s hs) (X s) v
    exact h.trans (mul_le_mul_of_nonneg_left (collisionMoment_mono_weight hb (hbase s hs) v) hGamma)
  have hgain (s : ℝ) (hs : s ∈ Icc 0 t) : W*|G s-H s| ≤ (2*A*Delta)*(psi s*K) := by
    have h := abs_collisionGain_toReal_sub_le_of_pointwise_gaussian_difference
      (q := f s) (r := g s) (A := A) (Delta := Delta) (b := beta s)
      (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) (hb.trans_le (hbase s hs))
      hA hDelta (sourceF s hs) (sourceG s hs) (difference s hs) (X s) v
    exact hweighted (by positivity) s hs (h.trans (mul_le_mul_of_nonneg_left
      (collisionMoment_mono_weight hb (hbase s hs) v) (by positivity)))
  have hDgain (s : ℝ) (hs : s ∈ Icc 0 t) :
      W*‖DG s-DH s‖ ≤ (2*A*Gamma+2*B*Delta)*(psi s*K) := by
    have h := norm_collisionGainSpatialDerivativeIntegral_sub_le_gaussian
      (q := f s) (r := g s) (D := D s) (E := E s) (A := A) (B := B)
      (Delta := Delta) (Gamma := Gamma) (b := beta s)
      (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) (hb.trans_le (hbase s hs))
      hA hB hDelta hGamma (sourceF s hs) (sourceG s hs) (hD s hs) (hE s hs)
      (Dcap s hs) (Ecap s hs) (difference s hs) (Ddifference s hs) (X s) v
    exact hweighted (by positivity) s hs (h.trans (mul_le_mul_of_nonneg_left
      (collisionMoment_mono_weight hb (hbase s hs) v) (by positivity)))
  have hGW (s : ℝ) (hs : s ∈ Icc 0 t) : W*|G s| ≤ A^2*(psi s*K) := by
    rw [abs_of_nonneg (show 0 ≤ G s from ENNReal.toReal_nonneg)]
    exact hweighted (sq_nonneg A) s hs (hsharpF s hs).1
  have hHW (s : ℝ) (hs : s ∈ Icc 0 t) : W*|H s| ≤ A^2*(psi s*K) := by
    rw [abs_of_nonneg (show 0 ≤ H s from ENNReal.toReal_nonneg)]
    exact hweighted (sq_nonneg A) s hs (hsharpG s hs).1
  have hDHW (s : ℝ) (hs : s ∈ Icc 0 t) : W*‖DH s‖ ≤ (2*A*B)*(psi s*K) :=
    hweighted (by positivity) s hs (hsharpG s hs).2
  have hiFinite : initial (x + (-t) • v,v) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (initialBound _)
  have haBound : a ≤ A0 * Real.exp (-beta 0 * ‖v‖ ^ 2) := by
    have h := (ENNReal.toReal_le_toReal hiFinite
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).2
      (initialBound (x + (-t) • v,v))
    simpa only [a, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h
  have haW : W*|a| ≤ A0*psi 0 := by
    rw [abs_of_nonneg (show 0 ≤ a from ENNReal.toReal_nonneg)]
    exact weighted_gaussian_of_gap hA0 (sq_nonneg _) (hgap 0 hzero) haBound
  have hDiW : W*‖Di‖ ≤ B0*psi 0 :=
    weighted_gaussian_of_gap hB0 (sq_nonneg _) (hgap 0 hzero) hiBound
  have hraw := weighted_frozenGainLossDerivativeFormula_sub_le
    (N := N) (M := M) (G := G) (H := H) (DN := DN) (DM := DM) (DG := DG) (DH := DH)
    (a := a) (W := W) (K := K) (A := A) (B := B) (A0 := A0) (B0 := B0)
    (Delta := Delta) (Gamma := Gamma) (t := t) (psi := psi)
    Di ht (Real.exp_nonneg _) hK hA hA0 hDelta hNi hMi hGi hHi hDNi hDMi hDGi hDHi
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg)
    (show Continuous psi by dsimp only [psi]; fun_prop) (fun _ _ => Real.exp_nonneg _)
    hfreq hDfreq hDMbound haW hDiW hGW hHW hgain hDHW hDgain
  have hI : t * psi 0 * K ≤ Ib := by
    simpa only [psi, sub_zero] using
      mul_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt hb hc ht v
  have hF : (∫ s in (0 : ℝ)..t, psi s * K) ≤ Fb :=
    integral_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt hb hc ht v
  have hP : (∫ s in (0 : ℝ)..t, (t-s) * psi s * K ^ 2) ≤ Pb :=
    integral_mul_timeGaussian_sq_integral_collisionKernel_mul_gaussian_le hb hc ht v
  have hQ0 : t ^ 2 * psi 0 * K ^ 2 ≤ Q0b := by
    simpa only [psi, sub_zero] using sq_timeGaussian_sq_collisionMoment_le hb hc ht v
  have hQ3 : (∫ s in (0 : ℝ)..t, (t-s) ^ 2 * psi s * K ^ 3) ≤ Q3b :=
    integral_sq_timeGaussian_cube_collisionMoment_le hb hc ht v
  refine ⟨Rf, Rg, hRf.1, hRf.2, hRg.1, hRg.2, hraw.trans ?_⟩
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hGamma
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hI hA0)
        (mul_le_mul_of_nonneg_left hF (by positivity)))
      (mul_le_mul_of_nonneg_left hP (sq_nonneg A))
  · apply mul_le_mul_of_nonneg_left _ hDelta
    exact add_le_add
      (add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hI hB0)
            (mul_le_mul_of_nonneg_left hQ0 (mul_nonneg hA0 hB)))
          (mul_le_mul_of_nonneg_left hF (by positivity)))
        (mul_le_mul_of_nonneg_left hP (by positivity)))
      (mul_le_mul_of_nonneg_left hQ3 (mul_nonneg (sq_nonneg A) hB))

end

end Boltzmann.Kinetic
