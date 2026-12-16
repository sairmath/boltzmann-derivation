module

public import Boltzmann.Estimates.PhysicalFrozenGainLossSpatialDerivative
public import Boltzmann.Estimates.PhysicalFrozenGainLossGaussianValue
public import Boltzmann.Estimates.GaussianCollisionTimeIntegral

/-!
# One-schedule Gaussian bound for the genuine physical frozen derivative

Source: locked paper, complete pages 5--7 and 188--189, the physical
gain-minus-loss equation and characteristic differentiation after (A.10).
Genuine every-point spatial derivatives of the INPUT remain explicit.
No derivative continuity, velocity continuity, or schedule regularity is
assumed. This is a one-step derivative estimate, not differentiability of
the current solution, an iteration invariant, or a convergence theorem.

The fixed base Gaussian supplies physical and time integrability first.
The same varying schedule is retained in the incoming gain Gaussian.
The actual derivative-frequency tail is bounded by B*(t-s)*J_b, retaining
its tail length before the gain integral. The fixed b/2 moment coefficient
is not another iteration reserve. Both real and packaged positive steps
have the SAME genuine derivative.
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

private theorem continuousOn_tail_of_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} {t : ℝ} (hF : IntervalIntegrable F volume 0 t) :
    ContinuousOn (fun s => ∫ r in s..t, F r) (uIcc 0 t) := by
  have hc := (continuousOn_primitive_interval' hF (right_mem_uIcc : t ∈ uIcc 0 t)).neg
  change ContinuousOn (fun s => -(∫ r in t..s, F r)) (uIcc 0 t) at hc
  simpa only [integral_symm t] using hc

private theorem weighted_literal_derivative_bound
    {t W K A B A0 B0 a : ℝ} (ht : 0 ≤ t) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (ha : 0 ≤ a)
    {N G psi : ℝ → ℝ} {DN DG : ℝ → Position d →L[ℝ] ℝ}
    {Di : Position d →L[ℝ] ℝ}
    (hNi : IntervalIntegrable N volume 0 t) (hGi : IntervalIntegrable G volume 0 t)
    (hDNi : IntervalIntegrable DN volume 0 t) (hDGi : IntervalIntegrable DG volume 0 t)
    (hN0 : ∀ s ∈ Icc 0 t, 0 ≤ N s) (hG0 : ∀ s, 0 ≤ G s)
    (hpsi : Continuous psi)
    (hDN : ∀ s ∈ Icc 0 t, ‖DN s‖ ≤ B * K)
    (hDi : W * ‖Di‖ ≤ B0) (hai : W * a ≤ A0 * psi 0)
    (hG : ∀ s ∈ Icc 0 t, W * G s ≤ A ^ 2 * (psi s * K))
    (hDG : ∀ s ∈ Icc 0 t, W * ‖DG s‖ ≤ (2 * A * B) * (psi s * K)) :
    let E := fun s => Real.exp (-(∫ r in s..t, N r))
    let J := fun s => ∫ r in s..t, DN r
    let R := E 0 • Di - (E 0 * a) • J 0 +
      ∫ s in (0 : ℝ)..t, E s • DG s - (E s * G s) • J s
    W * ‖R‖ ≤ B0 + B * (A0 * (t * psi 0 * K) +
      2 * A * (∫ s in (0 : ℝ)..t, psi s * K) +
        A ^ 2 * (∫ s in (0 : ℝ)..t, (t-s) * psi s * K ^ 2)) := by
  intro E J R
  have hEc : ContinuousOn E (uIcc 0 t) := (continuousOn_tail_of_integrable hNi).neg.rexp
  have hJc : ContinuousOn J (uIcc 0 t) := continuousOn_tail_of_integrable hDNi
  have hEGi : IntervalIntegrable (fun s => E s * G s) volume 0 t := hGi.continuousOn_mul hEc
  have hDHi : IntervalIntegrable (fun s => E s • DG s - (E s * G s) • J s) volume 0 t :=
    (hDGi.continuousOn_smul hEc).sub (hEGi.smul_continuousOn hJc)
  have hE (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ E s ∧ E s ≤ 1 := by
    refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
    exact integral_nonneg hs.2 (fun r hr => hN0 r ⟨hs.1.trans hr.1, hr.2⟩)
  have hJ (s : ℝ) (hs : s ∈ Icc 0 t) : ‖J s‖ ≤ B * (t-s) * K := by
    have htail : IntervalIntegrable DN volume s t := hDNi.mono_set (by
      rw [uIcc_of_le hs.2, uIcc_of_le ht]
      exact Icc_subset_Icc hs.1 le_rfl)
    calc
      _ ≤ ∫ r in s..t, B * K := intervalIntegral.norm_integral_le_of_norm_le hs.2
        (Eventually.of_forall fun r hr => hDN r ⟨hs.1.trans hr.1.le, hr.2⟩) intervalIntegrable_const
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 t) :
      W * ‖E s • DG s - (E s * G s) • J s‖ ≤
        B * (2 * A * (psi s * K) + A ^ 2 * ((t-s) * psi s * K ^ 2)) := by
    calc
      _ ≤ W * (‖E s • DG s‖ + ‖(E s * G s) • J s‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hW
      _ = (E s) * (W * ‖DG s‖) + (E s) * ((W * G s) * ‖J s‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hE s hs).1, abs_of_nonneg (mul_nonneg (hE s hs).1 (hG0 s))]
        ring
      _ ≤ W * ‖DG s‖ + (W * G s) * ‖J s‖ :=
        add_le_add (mul_le_of_le_one_left (mul_nonneg hW (norm_nonneg _)) (hE s hs).2)
          (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hW (hG0 s)) (norm_nonneg _)) (hE s hs).2)
      _ ≤ (2 * A * B) * (psi s * K) + (W * G s) * (B * (t-s) * K) :=
        add_le_add (hDG s hs) (mul_le_mul_of_nonneg_left (hJ s hs) (mul_nonneg hW (hG0 s)))
      _ ≤ (2 * A * B) * (psi s * K) + (A ^ 2 * (psi s * K)) * (B * (t-s) * K) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (hG s hs)
          (mul_nonneg (mul_nonneg hB (sub_nonneg.mpr hs.2)) hK))
      _ = _ := by ring
  have hzero : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hinit : W * ‖E 0 • Di - (E 0 * a) • J 0‖ ≤ B0 + B * A0 * (t * psi 0 * K) := by
    calc
      _ ≤ W * (‖E 0 • Di‖ + ‖(E 0 * a) • J 0‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hW
      _ = (E 0) * (W * ‖Di‖) + (E 0) * ((W * a) * ‖J 0‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hE 0 hzero).1, abs_of_nonneg (mul_nonneg (hE 0 hzero).1 ha)]
        ring
      _ ≤ W * ‖Di‖ + (W * a) * ‖J 0‖ :=
        add_le_add (mul_le_of_le_one_left (mul_nonneg hW (norm_nonneg _)) (hE 0 hzero).2)
          (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hW ha) (norm_nonneg _)) (hE 0 hzero).2)
      _ ≤ B0 + (W * a) * (B * t * K) :=
        add_le_add hDi (mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using hJ 0 hzero)
          (mul_nonneg hW ha))
      _ ≤ B0 + (A0 * psi 0) * (B * t * K) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hai (mul_nonneg (mul_nonneg hB ht) hK))
      _ = _ := by ring
  have hpi : IntervalIntegrable (fun s => psi s * K) volume 0 t :=
    (hpsi.mul continuous_const).intervalIntegrable 0 t
  have hti : IntervalIntegrable (fun s => (t-s) * psi s * K ^ 2) volume 0 t :=
    (((continuous_const.sub continuous_id).mul hpsi).mul continuous_const).intervalIntegrable 0 t
  have hint := intervalIntegral.integral_mono_on ht (hDHi.norm.const_mul W)
    (((hpi.const_mul (2 * A)).add (hti.const_mul (A ^ 2))).const_mul B) hpoint
  calc
    _ ≤ W * (‖E 0 • Di - (E 0 * a) • J 0‖ +
        ‖∫ s in (0 : ℝ)..t, E s • DG s - (E s * G s) • J s‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hW
    _ ≤ (B0 + B * A0 * (t * psi 0 * K)) +
        W * (∫ s in (0 : ℝ)..t, ‖E s • DG s - (E s * G s) • J s‖) := by
      rw [mul_add]
      exact add_le_add hinit (mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm ht) hW)
    _ ≤ (B0 + B * A0 * (t * psi 0 * K)) +
        ∫ s in (0 : ℝ)..t, B * (2 * A * (psi s * K) + A ^ 2 * ((t-s) * psi s * K ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact add_le_add le_rfl hint
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hpi.const_mul (2 * A)) (hti.const_mul (A ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring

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

/-- Genuine input derivatives and one Gaussian schedule give a genuine
derivative of BOTH representations of the actual positive step, with the
explicit initial-tail, gain, and retained-tail-square time coefficients.
All physical/time integrability is derived. No derivative or velocity
continuity and no regularity of the schedule are added. -/
theorem exists_hasFDerivAt_physicalFrozenGainLossStep_gaussian_bound_of_schedule
    {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    {D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ}
    {beta : ℝ → ℝ} {A B A0 B0 b c t : ℝ}
    (hf : Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2))
    (hDmeas : Measurable (fun p : ℝ × PhasePoint d => D p.1 p.2))
    (ht : 0 ≤ t) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0)
    (hbase : ∀ s ∈ Icc 0 t, b ≤ beta s)
    (hgap : ∀ s ∈ Icc 0 t, c * (t-s) ≤ beta s - beta t)
    (source : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta s * ‖z.2‖ ^ 2)))
    (hD : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (f s (y,z.2)).toReal) (D s z) z.1)
    (derivativeBound : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      ‖D s z‖ ≤ B * Real.exp (-beta s * ‖z.2‖ ^ 2))
    (initialBound : ∀ z : PhasePoint d,
      initial z ≤ ENNReal.ofReal A0 * ENNReal.ofReal (Real.exp (-beta 0 * ‖z.2‖ ^ 2)))
    (x : Position d) (v : Velocity d) {Di : Position d →L[ℝ] ℝ}
    (hi : HasFDerivAt (fun y : Position d => (initial (y,v)).toReal) Di (x + (-t) • v))
    (hiBound : ‖Di‖ ≤ B0 * Real.exp (-beta 0 * ‖v‖ ^ 2)) :
    let H := (collisionLocalizationMass (b / 2) d).toReal
    ∃ R : Position d →L[ℝ] ℝ,
      HasFDerivAt (fun y : Position d => physicalFrozenGainLossStepReal initial f t (y,v)) R x ∧
      HasFDerivAt (fun y : Position d => (physicalFrozenGainLossStep initial f t (y,v)).toReal) R x ∧
      Real.exp (beta t * ‖v‖ ^ 2) * ‖R‖ ≤ B0 + B *
        (A0 * (H * (Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t)) +
          2 * A * (H * (2 * Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t)) +
          A ^ 2 * (H ^ 2 * (2 * t / c + (1 + 2 / b) ^ 2 * t ^ 2))) := by
  intro H
  let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
  let X : ℝ → Position d := fun s => x + (s-t) • v
  let N := fun s => (collisionLossFrequency (f s) (X s) v).toReal
  let G := fun s => (collisionGain (f s) (X s) v).toReal
  let DN := fun s => ∫ p : Velocity d × CollisionNormal d,
    collisionLossFrequencySpatialDerivativeIntegrand (D s) (X s) v p.1 p.2 ∂μ
  let DG := fun s => ∫ p : Velocity d × CollisionNormal d,
    collisionGainSpatialDerivativeIntegrand (f s) (D s) (X s) v p.1 p.2 ∂μ
  let E := fun s => Real.exp (-(∫ r in s..t, N r))
  let J := fun s => ∫ r in s..t, DN r
  let a := (initial (x + (-t) • v,v)).toReal
  let R := E 0 • Di - (E 0 * a) • J 0 +
    ∫ s in (0 : ℝ)..t, E s • DG s - (E s * G s) • J s
  let K := ∫ p : Velocity d × CollisionNormal d,
    collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2) ∂μ
  let W := Real.exp (beta t * ‖v‖ ^ 2)
  let psi := fun s : ℝ => Real.exp (-(c * (t-s)) * ‖v‖ ^ 2)
  have hK : 0 ≤ K := MeasureTheory.integral_nonneg fun p =>
    mul_nonneg (collisionKernel_nonneg _ _ _) (Real.exp_nonneg _)
  have hzero : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have sourceBase (s : ℝ) (hs : s ∈ Icc 0 t) (z : PhasePoint d) :
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) :=
    (source s hs z).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (gaussian_mono_weight (hbase s hs) z.2)))
  have derivativeBase (s : ℝ) (hs : s ∈ Icc 0 t) (z : PhasePoint d) :
      ‖D s z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2) :=
    (derivativeBound s hs z).trans
      (mul_le_mul_of_nonneg_left (gaussian_mono_weight (hbase s hs) z.2) hB)
  have hR := hasFDerivAt_physicalFrozenGainLossStep_of_gaussian_spatial_derivative
    (d := d) (t := t) (A := A) (B := B) (b := b) (initial := initial) (f := f) (D := D) (Di := Di)
    ht hb hA hB hf hDmeas sourceBase hD derivativeBase x v hi
  change HasFDerivAt (fun y : Position d => physicalFrozenGainLossStepReal initial f t (y,v)) R x ∧
    HasFDerivAt (fun y : Position d => (physicalFrozenGainLossStep initial f t (y,v)).toReal) R x at hR
  obtain ⟨hphysical, hNi, hGi, _⟩ :=
    physicalFrozenGainLossCoefficients_intervalIntegrable_of_pointwise_gaussian
      (d := d) (f := f) (A := A) (b := b) (t := t)
      hf ht hb sourceBase (x,v)
  change IntervalIntegrable N volume 0 t at hNi
  change IntervalIntegrable G volume 0 t at hGi
  have hmap : Measurable (fun s : ℝ => (s, (X s, v))) := by
    dsimp only [X]
    fun_prop
  have hDNm0 := measurable_collisionLossFrequencySpatialDerivativeIntegral_with_parameter
    (d := d) (α := ℝ) (D := D) hDmeas
  have hDGm0 := measurable_collisionGainSpatialDerivativeIntegral_with_parameter
    (d := d) (α := ℝ) (q := f) (D := D) hf hDmeas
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
  have hDNi := time_integrable_of_measurable_norm_bound (F := DN) ht hDNm hDNbound
  have hDGi := time_integrable_of_measurable_norm_bound (F := DG) ht hDGm hDGbound
  have hsharp (s : ℝ) (hs : s ∈ Icc 0 t) :
      G s ≤ (A ^ 2 * Real.exp (-beta s * ‖v‖ ^ 2)) * K ∧
      ‖DG s‖ ≤ (2 * A * B * Real.exp (-beta s * ‖v‖ ^ 2)) * K :=
    gain_and_derivative_with_base (q := f s) (D := D s) (A := A) (B := B) (b := b) (eta := beta s)
      (hf.comp measurable_prodMk_left) hb hA hB
      (hbase s hs) (source s hs) (hD s hs) (derivativeBound s hs) (X s) v
  have hGW (s : ℝ) (hs : s ∈ Icc 0 t) : W * G s ≤ A ^ 2 * (psi s * K) := by
    have h := weighted_gaussian_of_gap (mul_nonneg (sq_nonneg A) hK) (sq_nonneg ‖v‖)
      (hgap s hs) (by nlinarith only [(hsharp s hs).1] :
        G s ≤ (A ^ 2 * K) * Real.exp (-beta s * ‖v‖ ^ 2))
    dsimp only [W, psi]
    nlinarith only [h]
  have hDGW (s : ℝ) (hs : s ∈ Icc 0 t) : W * ‖DG s‖ ≤ (2 * A * B) * (psi s * K) := by
    have h := weighted_gaussian_of_gap (by positivity : 0 ≤ (2 * A * B) * K) (sq_nonneg ‖v‖)
      (hgap s hs) (by nlinarith only [(hsharp s hs).2] :
        ‖DG s‖ ≤ ((2 * A * B) * K) * Real.exp (-beta s * ‖v‖ ^ 2))
    dsimp only [W, psi]
    nlinarith only [h]
  have hiFinite : initial (x + (-t) • v,v) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (initialBound _)
  have haBound : a ≤ A0 * Real.exp (-beta 0 * ‖v‖ ^ 2) := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (initialBound (x + (-t) • v,v))
    simpa only [a, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h
  have haW : W * a ≤ A0 * psi 0 := weighted_gaussian_of_gap hA0 (sq_nonneg _) (hgap 0 hzero) haBound
  have hDiW : W * ‖Di‖ ≤ B0 := by
    have h := weighted_gaussian_of_gap hB0 (sq_nonneg _) (hgap 0 hzero) hiBound
    refine h.trans (mul_le_of_le_one_right hB0 ?_)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hc.le (sub_nonneg.mpr hzero.2))) (sq_nonneg _))
  have hraw := weighted_literal_derivative_bound
    (d := d) (t := t) (W := W) (K := K) (A := A) (B := B) (A0 := A0) (B0 := B0) (a := a)
    (N := N) (G := G) (psi := psi) (DN := DN) (DG := DG) (Di := Di)
    ht (Real.exp_nonneg _) hK hB
    ENNReal.toReal_nonneg hNi hGi hDNi hDGi (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) (show Continuous psi by dsimp only [psi]; fun_prop)
    hDNbound hDiW haW hGW hDGW
  change W * ‖R‖ ≤ B0 + B * (A0 * (t * psi 0 * K) +
    2 * A * (∫ s in (0 : ℝ)..t, psi s * K) +
      A ^ 2 * (∫ s in (0 : ℝ)..t, (t-s) * psi s * K ^ 2)) at hraw
  refine ⟨R, hR.1, hR.2, hraw.trans ?_⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hB
  apply add_le_add
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hA0
      simpa only [psi, sub_zero] using
        mul_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt hb hc ht v
    · exact mul_le_mul_of_nonneg_left
        (integral_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt hb hc ht v)
        (mul_nonneg (by norm_num) hA)
  · exact mul_le_mul_of_nonneg_left
      (integral_mul_timeGaussian_sq_integral_collisionKernel_mul_gaussian_le hb hc ht v)
      (sq_nonneg _)

end

end Boltzmann.Kinetic
