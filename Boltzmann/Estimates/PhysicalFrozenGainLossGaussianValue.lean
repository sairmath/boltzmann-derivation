module

public import Boltzmann.Estimates.PhysicalFrozenGainLossStep
public import Boltzmann.Estimates.CollisionGainLossParameterizedDerivative
public import Boltzmann.Estimates.FrozenGainLossStability

/-!
# The physical positive frozen step under one Gaussian schedule

Source: locked paper, complete pages 5--7 and 188--189, the actual gain
and loss in (1.13) and the characteristic geometry in (A.6)--(A.7).
The full sphere and positive collision kernel are unchanged.

A fixed positive base Gaussian first proves physical coefficient
finiteness and genuine time integrability. Only afterwards is the
nonnegative attenuation bounded by one and the single schedule gap used
in the gain estimate. No measurability or continuity of the schedule is
needed: the time majorant is a continuous exponential at a fixed target.
This is the raw value estimate, not an invariant, convergence, ordinary
Bol-norm, or spatial derivative theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal Interval
open intervalIntegral

noncomputable section

variable {d : ℕ}

private theorem weaken_pointwise_gaussian
    {q : NonnegativePhaseDensity d} {A b eta : ℝ} (hbe : b ≤ eta)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-eta * ‖z.2‖ ^ 2)))
    (z : PhasePoint d) :
    q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) := by
  refine (source z).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg ‖z.2‖]

private theorem gain_le_pointwise_majorant
    {q : NonnegativePhaseDensity d} (A b : ℝ) (x : Position d)
    (source : ∀ u : Velocity d,
      q (x, u) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)))
    (v : Velocity d) : collisionGain q x v ≤ gaussianCollisionMajorant A b v := by
  unfold collisionGain gaussianCollisionMajorant
  calc
    _ ≤ ∫⁻ v₁ : Velocity d, ∫⁻ ω : CollisionNormal d,
        (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
          (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
            ∂collisionSphereMeasure d ∂volume :=
      lintegral_mono fun v₁ => lintegral_mono fun ω =>
        collisionGainIntegrand_le_gaussian A b x source v v₁ ω
    _ = _ := by
      simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]

private theorem intervalIntegrable_of_measurable_nonneg_bounded
    {F : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t) (hF : Measurable F)
    (h0 : ∀ s, 0 ≤ F s) (hbound : ∀ s ∈ Icc 0 t, F s ≤ M) :
    IntervalIntegrable F volume 0 t := by
  have hconst : IntervalIntegrable (fun _ : ℝ => M) volume 0 t := intervalIntegrable_const
  apply intervalIntegrable_iff.mpr
  apply (intervalIntegrable_iff.mp hconst).mono' hF.aestronglyMeasurable
  rw [uIoc_of_le ht]
  apply (ae_restrict_iff' measurableSet_Ioc).2
  exact Eventually.of_forall fun s hs => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 s)]
    exact hbound s ⟨hs.1.le, hs.2⟩

/-- Uniform pointwise base Gaussian data give actual physical finiteness,
time L1 for both coefficients, and time L1 for the literal attenuated gain.
These facts precede the value comparison; they are not consequences of
the totalized real integral or ofReal packaging. -/
theorem physicalFrozenGainLossCoefficients_intervalIntegrable_of_pointwise_gaussian
    {f : TimeDependentDensity d} {A b t : ℝ}
    (hf : Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2))
    (ht : 0 ≤ t) (hb : 0 < b)
    (source : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (z : PhasePoint d) :
    (∀ s ∈ Icc 0 t,
      CollisionIntegralsFinite (f s) (freeTransport (s-t) z).1 z.2 ∧
        collisionLossFrequency (f s) (freeTransport (s-t) z).1 z.2 ≠ ⊤) ∧
      IntervalIntegrable
        (fun s => (collisionLossFrequency (f s) (freeTransport (s-t) z).1 z.2).toReal)
        volume 0 t ∧
      IntervalIntegrable
        (fun s => (collisionGain (f s) (freeTransport (s-t) z).1 z.2).toReal)
        volume 0 t ∧
      IntervalIntegrable (fun s =>
        Real.exp (-(∫ r in s..t,
          (collisionLossFrequency (f r) (freeTransport (r-t) z).1 z.2).toReal)) *
            (collisionGain (f s) (freeTransport (s-t) z).1 z.2).toReal) volume 0 t := by
  let N := fun s => (collisionLossFrequency (f s) (freeTransport (s-t) z).1 z.2).toReal
  let G := fun s => (collisionGain (f s) (freeTransport (s-t) z).1 z.2).toReal
  have hmap : Measurable (fun s : ℝ => (s, freeTransport (s-t) z)) := by
    unfold freeTransport
    fun_prop
  have hNm0 := (measurable_collisionLossFrequency_with_parameter (q := f) hf).ennreal_toReal
  have hGm0 := (measurable_collisionGain_with_parameter (F := f) hf).ennreal_toReal
  have hNm : Measurable N := by
    simpa only [N, Function.comp_def, freeTransport_velocity] using hNm0.comp hmap
  have hGm : Measurable G := by
    simpa only [G, Function.comp_def, freeTransport_velocity] using hGm0.comp hmap
  have hfreq (s : ℝ) (hs : s ∈ Icc 0 t) :
      collisionLossFrequency (f s) (freeTransport (s-t) z).1 z.2 ≤
        gaussianCollisionFrequencyMajorant A b z.2 :=
    collisionLossFrequency_le_gaussianMajorant_of_ae_velocity_gaussian _
      (Eventually.of_forall fun u => source s hs (_, u)) _
  have hgain (s : ℝ) (hs : s ∈ Icc 0 t) :
      collisionGain (f s) (freeTransport (s-t) z).1 z.2 ≤ gaussianCollisionMajorant A b z.2 :=
    gain_le_pointwise_majorant A b _ (fun u => source s hs (_, u)) _
  have hphysical : ∀ s ∈ Icc 0 t,
      CollisionIntegralsFinite (f s) (freeTransport (s-t) z).1 z.2 ∧
        collisionLossFrequency (f s) (freeTransport (s-t) z).1 z.2 ≠ ⊤ := by
    intro s hs
    exact ⟨collisionIntegralsFinite_of_pointwise_gaussian A hb _ (fun u => source s hs (_, u)) _,
      ne_top_of_le_ne_top (gaussianCollisionFrequencyMajorant_ne_top A hb z.2) (hfreq s hs)⟩
  have hNi : IntervalIntegrable N volume 0 t :=
    intervalIntegrable_of_measurable_nonneg_bounded ht hNm
      (fun _ => ENNReal.toReal_nonneg) (fun s hs =>
        ENNReal.toReal_mono (gaussianCollisionFrequencyMajorant_ne_top A hb z.2) (hfreq s hs))
  have hGi : IntervalIntegrable G volume 0 t :=
    intervalIntegrable_of_measurable_nonneg_bounded ht hGm
      (fun _ => ENNReal.toReal_nonneg) (fun s hs =>
        ENNReal.toReal_mono (gaussianCollisionMajorant_ne_top A hb z.2) (hgain s hs))
  exact ⟨hphysical, hNi, hGi,
    (frozenGainLossFlow_stability_intervalIntegrable ht hNi hNi hGi hGi).2.2.1⟩

private theorem gain_toReal_le_gaussian_with_base
    {q : NonnegativePhaseDensity d} {A b eta : ℝ}
    (hq : Measurable q) (hb : 0 < b) (hA : 0 ≤ A) (hbe : b ≤ eta)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-eta * ‖z.2‖ ^ 2)))
    (x : Position d) (v : Velocity d) :
    (collisionGain q x v).toReal ≤ (A ^ 2 * Real.exp (-eta * ‖v‖ ^ 2)) *
      ∫ p : Velocity d × CollisionNormal d,
        collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) := by
  have finite := collisionIntegralsFinite_of_pointwise_gaussian A hb x
    (fun u => weaken_pointwise_gaussian hbe source (x, u)) v
  have hi := integrable_collisionGainRealIntegrand hq finite
  rw [(collisionGain_toReal_eq_iteratedIntegral hq finite).trans (integral_prod _ hi).symm,
    ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono hi ((integrable_collisionKernel_mul_gaussian hb v).const_mul _)
  intro p
  have he := collisionGainIntegrand_le_gaussian A eta x (fun u => source (x, u)) v p.1 p.2
  have htop : (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-eta * ‖v‖ ^ 2))) *
      (collisionKernelENNReal v p.1 p.2 * ENNReal.ofReal (Real.exp (-eta * ‖p.1‖ ^ 2))) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hr := ENNReal.toReal_mono htop he
  simp only [collisionGainIntegrand_toReal, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    collisionKernelENNReal, ENNReal.toReal_ofReal (collisionKernel_nonneg _ _ _)] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (collisionKernel_nonneg _ _ _)) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)))
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg ‖p.1‖]

/-- The actual positive frozen step has the raw weighted Gaussian bound
under ONE schedule. The source caps derive all physical/time finiteness;
the schedule itself needs no measurability or continuity hypothesis. -/
theorem physicalFrozenGainLossStep_weighted_toReal_le_of_gaussian_schedule
    {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    {beta : ℝ → ℝ} {A A0 b c t : ℝ}
    (hf : Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2))
    (ht : 0 ≤ t) (hb : 0 < b) (hc : 0 < c) (hA : 0 ≤ A) (hA0 : 0 ≤ A0)
    (hbase : ∀ s ∈ Icc 0 t, b ≤ beta s)
    (hgap : ∀ s ∈ Icc 0 t, c * (t-s) ≤ beta s - beta t)
    (source : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta s * ‖z.2‖ ^ 2)))
    (initialBound : ∀ z : PhasePoint d,
      initial z ≤ ENNReal.ofReal A0 * ENNReal.ofReal (Real.exp (-beta 0 * ‖z.2‖ ^ 2)))
    (z : PhasePoint d) :
    Real.exp (beta t * ‖z.2‖ ^ 2) * (physicalFrozenGainLossStep initial f t z).toReal ≤
      A0 + A ^ 2 * (∫ s in (0 : ℝ)..t,
        Real.exp (-(c * (t-s)) * ‖z.2‖ ^ 2) *
          (∫ p : Velocity d × CollisionNormal d,
            collisionKernel z.2 p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
              ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)))) := by
  let N := fun s => (collisionLossFrequency (f s) (freeTransport (s-t) z).1 z.2).toReal
  let G := fun s => (collisionGain (f s) (freeTransport (s-t) z).1 z.2).toReal
  let W := Real.exp (beta t * ‖z.2‖ ^ 2)
  let J := ∫ p : Velocity d × CollisionNormal d,
    collisionKernel z.2 p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
      ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))
  let E := fun s => Real.exp (-(∫ r in s..t, N r))
  let a := (initial (freeTransport (-t) z)).toReal
  have baseSource := fun s hs u => weaken_pointwise_gaussian (hbase s hs) (source s hs) u
  obtain ⟨hphysical, hNi, hGi, hEGi⟩ :=
    physicalFrozenGainLossCoefficients_intervalIntegrable_of_pointwise_gaussian hf ht hb baseSource z
  have hE (s : ℝ) (hs : s ∈ Icc 0 t) : E s ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (integral_nonneg hs.2 (fun _ _ => ENNReal.toReal_nonneg))
  have hJ : 0 ≤ J := MeasureTheory.integral_nonneg fun p =>
    mul_nonneg (collisionKernel_nonneg _ _ _) (Real.exp_nonneg _)
  have hz : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hweight : beta t ≤ beta 0 := by
    have h := hgap 0 hz
    have hct := mul_nonneg hc.le ht
    simp only [sub_zero] at h
    linarith
  have hinitR : initial (freeTransport (-t) z) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (initialBound _)
  have hainit : a ≤ A0 * Real.exp (-beta 0 * ‖z.2‖ ^ 2) := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (initialBound (freeTransport (-t) z))
    simpa only [a, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), freeTransport_velocity] using h
  have hinit : W * (E 0 * a) ≤ A0 := by
    calc
      _ ≤ W * a := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left ENNReal.toReal_nonneg (hE 0 hz)) (Real.exp_nonneg _)
      _ ≤ W * (A0 * Real.exp (-beta 0 * ‖z.2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hainit (Real.exp_nonneg _)
      _ = A0 * Real.exp ((beta t - beta 0) * ‖z.2‖ ^ 2) := by
        dsimp only [W]
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ A0 := mul_le_of_le_one_right hA0 (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hweight) (sq_nonneg _)))
  have hmajorant : IntervalIntegrable
      (fun s : ℝ => Real.exp (-(c * (t-s)) * ‖z.2‖ ^ 2) * J) volume 0 t := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 t) :
      W * (E s * G s) ≤ A ^ 2 * (Real.exp (-(c * (t-s)) * ‖z.2‖ ^ 2) * J) := by
    have hgain := gain_toReal_le_gaussian_with_base
      (hf.comp measurable_prodMk_left) hb hA (hbase s hs) (source s hs)
      (freeTransport (s-t) z).1 z.2
    calc
      _ ≤ W * G s := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left ENNReal.toReal_nonneg (hE s hs)) (Real.exp_nonneg _)
      _ ≤ W * ((A ^ 2 * Real.exp (-beta s * ‖z.2‖ ^ 2)) * J) :=
        mul_le_mul_of_nonneg_left hgain (Real.exp_nonneg _)
      _ = A ^ 2 * (Real.exp ((beta t-beta s) * ‖z.2‖ ^ 2) * J) := by
        dsimp only [W]
        rw [← mul_assoc, mul_left_comm _ (A ^ 2), mul_assoc (A ^ 2), ← Real.exp_add]
        congr 3
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hgap s hs])
          (sq_nonneg _))) hJ) (sq_nonneg _)
  have htime := integral_mono_on ht (hEGi.const_mul W) (hmajorant.const_mul (A ^ 2)) hpoint
  rw [(physicalFrozenGainLossStep_finite_and_toReal initial f ht z).2]
  change W * (E 0 * a + ∫ s in (0 : ℝ)..t, E s * G s) ≤ _
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  exact (add_le_add hinit htime).trans_eq (by rw [intervalIntegral.integral_const_mul])

end

end Boltzmann.Kinetic
