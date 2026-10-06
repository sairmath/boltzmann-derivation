module

public import Boltzmann.Estimates.PhysicalFrozenGainLossGaussianValue
public import Boltzmann.Estimates.SeparateGainFrequencyDifference
public import Boltzmann.Estimates.GaussianCollisionTimeIntegral

/-!
# One-schedule stability of the actual positive physical step

Source: locked paper, complete pages 5--7 and 188--189, the separate
physical gain/loss and exact backward characteristic in (1.13), (A.6).
The same initial density and one varying Gaussian schedule are retained.

Both fixed-base physical coefficient finiteness and genuine time L1 are
derived before scalar attenuation stability is applied. Separate gain
and frequency differences come from their actual product integrals, not
from signed-Q bounds. The frequency-difference tail retains its exact
length t-s before it is multiplied by the gain. No product of arbitrary
L1 functions, beta regularity, desired stability premise, contraction,
Cauchy convergence, or current-solution derivative claim is used.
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
  have sourceBase (z : PhasePoint d) :
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) :=
    (source z).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (gaussian_mono_weight hbe z.2)))
  have finite := collisionIntegralsFinite_of_pointwise_gaussian A hb x (fun u => sourceBase (x,u)) v
  have hi := integrable_collisionGainRealIntegrand hq finite
  rw [(collisionGain_toReal_eq_iteratedIntegral hq finite).trans (integral_prod _ hi).symm,
    ← MeasureTheory.integral_const_mul]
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

private theorem weighted_same_initial_flow_stability
    {N M G H psi : ℝ → ℝ} {a W K A A0 Delta t : ℝ}
    (ht : 0 ≤ t) (hW : 0 ≤ W) (hK : 0 ≤ K) (hDelta : 0 ≤ Delta)
    (hNi : IntervalIntegrable N volume 0 t) (hMi : IntervalIntegrable M volume 0 t)
    (hGi : IntervalIntegrable G volume 0 t) (hHi : IntervalIntegrable H volume 0 t)
    (hN0 : ∀ s ∈ Icc 0 t, 0 ≤ N s) (hM0 : ∀ s ∈ Icc 0 t, 0 ≤ M s)
    (hpsi : Continuous psi)
    (hfreq : ∀ s ∈ Icc 0 t, |N s - M s| ≤ Delta * K)
    (hainit : W * |a| ≤ A0 * psi 0)
    (hgain : ∀ s ∈ Icc 0 t, W * |G s - H s| ≤ (2 * A * Delta) * (psi s * K))
    (hvalue : ∀ s ∈ Icc 0 t, W * |H s| ≤ A ^ 2 * (psi s * K)) :
    W * |frozenGainLossFlow a N G t - frozenGainLossFlow a M H t| ≤
      Delta * (A0 * (t * psi 0 * K) +
        2 * A * (∫ s in (0 : ℝ)..t, psi s * K) +
          A ^ 2 * (∫ s in (0 : ℝ)..t, (t-s) * psi s * K ^ 2)) := by
  let L := fun s => ∫ r in s..t, |N r - M r|
  obtain ⟨_, _, _, _, hNMi, hGHi, hHLi, _⟩ :=
    frozenGainLossFlow_stability_intervalIntegrable ht hNi hMi hGi hHi
  have htail (s : ℝ) (hs : s ∈ Icc 0 t) : L s ≤ Delta * (t-s) * K := by
    have hi : IntervalIntegrable (fun r => |N r - M r|) volume s t := hNMi.mono_set (by
      rw [uIcc_of_le hs.2, uIcc_of_le ht]
      exact Icc_subset_Icc hs.1 le_rfl)
    calc
      _ ≤ ∫ r in s..t, Delta * K := intervalIntegral.integral_mono_on hs.2 hi intervalIntegrable_const
        (fun r hr => hfreq r ⟨hs.1.trans hr.1, hr.2⟩)
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have hzero : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hinitial : W * (|a| * L 0) ≤ Delta * A0 * (t * psi 0 * K) := by
    calc
      _ = (W * |a|) * L 0 := by ring
      _ ≤ (W * |a|) * (Delta * t * K) := mul_le_mul_of_nonneg_left
        (by simpa only [sub_zero] using htail 0 hzero) (mul_nonneg hW (abs_nonneg _))
      _ ≤ (A0 * psi 0) * (Delta * t * K) := mul_le_mul_of_nonneg_right hainit
        (mul_nonneg (mul_nonneg hDelta ht) hK)
      _ = _ := by ring
  have htailpoint (s : ℝ) (hs : s ∈ Icc 0 t) :
      W * (|H s| * L s) ≤ (A ^ 2 * Delta) * ((t-s) * psi s * K ^ 2) := by
    calc
      _ = (W * |H s|) * L s := by ring
      _ ≤ (W * |H s|) * (Delta * (t-s) * K) :=
        mul_le_mul_of_nonneg_left (htail s hs) (mul_nonneg hW (abs_nonneg _))
      _ ≤ (A ^ 2 * (psi s * K)) * (Delta * (t-s) * K) :=
        mul_le_mul_of_nonneg_right (hvalue s hs)
          (mul_nonneg (mul_nonneg hDelta (sub_nonneg.mpr hs.2)) hK)
      _ = _ := by ring
  have hpi : IntervalIntegrable (fun s => psi s * K) volume 0 t :=
    (hpsi.mul continuous_const).intervalIntegrable 0 t
  have hti : IntervalIntegrable (fun s => (t-s) * psi s * K ^ 2) volume 0 t :=
    (((continuous_const.sub continuous_id).mul hpsi).mul continuous_const).intervalIntegrable 0 t
  have hgainInt := intervalIntegral.integral_mono_on ht (hGHi.const_mul W)
    (hpi.const_mul (2 * A * Delta)) hgain
  have htailInt := intervalIntegral.integral_mono_on ht (hHLi.const_mul W)
    (hti.const_mul (A ^ 2 * Delta)) htailpoint
  have hscalar := abs_frozenGainLossFlow_sub_le ht hNi hMi hGi hHi hN0 hM0 a a
  simp only [sub_self, abs_zero, zero_add] at hscalar
  calc
    _ ≤ W * (|a| * L 0 + (∫ s in (0 : ℝ)..t, |G s - H s|) +
        ∫ s in (0 : ℝ)..t, |H s| * L s) := mul_le_mul_of_nonneg_left hscalar hW
    _ ≤ Delta * A0 * (t * psi 0 * K) +
        (∫ s in (0 : ℝ)..t, (2 * A * Delta) * (psi s * K)) +
          ∫ s in (0 : ℝ)..t, (A ^ 2 * Delta) * ((t-s) * psi s * K ^ 2) := by
      rw [mul_add, mul_add]
      have hgainScaled : W * (∫ s in (0 : ℝ)..t, |G s - H s|) ≤
          ∫ s in (0 : ℝ)..t, (2 * A * Delta) * (psi s * K) := by
        rw [← intervalIntegral.integral_const_mul]
        exact hgainInt
      have htailScaled : W * (∫ s in (0 : ℝ)..t, |H s| * L s) ≤
          ∫ s in (0 : ℝ)..t, (A ^ 2 * Delta) * ((t-s) * psi s * K ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact htailInt
      exact add_le_add (add_le_add hinitial hgainScaled) htailScaled
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring

/-- The actual positive steps with the SAME initial density satisfy the
explicit one-schedule Gaussian stability estimate. Physical coefficient
finiteness/time L1 and all tail-product L1 are proved before comparison.
No desired stability, contraction, or convergence premise is assumed. -/
theorem physicalFrozenGainLossStep_weighted_difference_le_of_gaussian_schedule
    {initial : NonnegativePhaseDensity d} {f g : TimeDependentDensity d}
    {beta : ℝ → ℝ} {A A0 Delta b c t : ℝ}
    (hf : Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2))
    (hg : Measurable (fun p : ℝ × PhasePoint d => g p.1 p.2))
    (ht : 0 ≤ t) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 ≤ A) (hA0 : 0 ≤ A0) (hDelta : 0 ≤ Delta)
    (hbase : ∀ s ∈ Icc 0 t, b ≤ beta s)
    (hgap : ∀ s ∈ Icc 0 t, c * (t-s) ≤ beta s - beta t)
    (sourceF : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta s * ‖z.2‖ ^ 2)))
    (sourceG : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      g s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta s * ‖z.2‖ ^ 2)))
    (initialBound : ∀ z : PhasePoint d,
      initial z ≤ ENNReal.ofReal A0 * ENNReal.ofReal (Real.exp (-beta 0 * ‖z.2‖ ^ 2)))
    (difference : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      |(f s z).toReal - (g s z).toReal| ≤ Delta * Real.exp (-beta s * ‖z.2‖ ^ 2))
    (z : PhasePoint d) :
    let H := (collisionLocalizationMass (b / 2) d).toReal
    Real.exp (beta t * ‖z.2‖ ^ 2) *
        |(physicalFrozenGainLossStep initial f t z).toReal -
          (physicalFrozenGainLossStep initial g t z).toReal| ≤
      Delta * (A0 * (H * (Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t)) +
        2 * A * (H * (2 * Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t)) +
        A ^ 2 * (H ^ 2 * (2 * t / c + (1 + 2 / b) ^ 2 * t ^ 2))) := by
  intro H
  let N := fun s => (collisionLossFrequency (f s) (freeTransport (s-t) z).1 z.2).toReal
  let M := fun s => (collisionLossFrequency (g s) (freeTransport (s-t) z).1 z.2).toReal
  let G := fun s => (collisionGain (f s) (freeTransport (s-t) z).1 z.2).toReal
  let Q := fun s => (collisionGain (g s) (freeTransport (s-t) z).1 z.2).toReal
  let a := (initial (freeTransport (-t) z)).toReal
  let W := Real.exp (beta t * ‖z.2‖ ^ 2)
  let psi := fun s : ℝ => Real.exp (-(c * (t-s)) * ‖z.2‖ ^ 2)
  let K := ∫ p : Velocity d × CollisionNormal d,
    collisionKernel z.2 p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
      ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))
  have hK : 0 ≤ K := MeasureTheory.integral_nonneg fun p =>
    mul_nonneg (collisionKernel_nonneg _ _ _) (Real.exp_nonneg _)
  have hzero : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have baseF (s : ℝ) (hs : s ∈ Icc 0 t) (u : PhasePoint d) :
      f s u ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u.2‖ ^ 2)) :=
    (sourceF s hs u).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (gaussian_mono_weight (hbase s hs) u.2)))
  have baseG (s : ℝ) (hs : s ∈ Icc 0 t) (u : PhasePoint d) :
      g s u ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u.2‖ ^ 2)) :=
    (sourceG s hs u).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (gaussian_mono_weight (hbase s hs) u.2)))
  obtain ⟨hphysicalF, hNi, hGi, _⟩ :=
    physicalFrozenGainLossCoefficients_intervalIntegrable_of_pointwise_gaussian
      (f := f) (A := A) (b := b) (t := t) hf ht hb baseF z
  obtain ⟨hphysicalG, hMi, hQi, _⟩ :=
    physicalFrozenGainLossCoefficients_intervalIntegrable_of_pointwise_gaussian
      (f := g) (A := A) (b := b) (t := t) hg ht hb baseG z
  have hfreq (s : ℝ) (hs : s ∈ Icc 0 t) : |N s - M s| ≤ Delta * K := by
    have h := abs_collisionLossFrequency_toReal_sub_le_of_pointwise_gaussian_difference
      (q := f s) (r := g s) (A := A) (Delta := Delta) (b := beta s)
      (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) (hb.trans_le (hbase s hs))
      (sourceF s hs) (sourceG s hs) (difference s hs) (freeTransport (s-t) z).1 z.2
    exact h.trans (mul_le_mul_of_nonneg_left (collisionMoment_mono_weight hb (hbase s hs) z.2) hDelta)
  have hgain (s : ℝ) (hs : s ∈ Icc 0 t) :
      W * |G s - Q s| ≤ (2 * A * Delta) * (psi s * K) := by
    have h := abs_collisionGain_toReal_sub_le_of_pointwise_gaussian_difference
      (q := f s) (r := g s) (A := A) (Delta := Delta) (b := beta s)
      (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) (hb.trans_le (hbase s hs))
      hA hDelta (sourceF s hs) (sourceG s hs) (difference s hs) (freeTransport (s-t) z).1 z.2
    have hm := h.trans (mul_le_mul_of_nonneg_left (collisionMoment_mono_weight hb (hbase s hs) z.2)
      (by positivity : 0 ≤ 2 * A * Delta * Real.exp (-beta s * ‖z.2‖ ^ 2)))
    have hw := weighted_gaussian_of_gap (by positivity : 0 ≤ (2 * A * Delta) * K)
      (sq_nonneg ‖z.2‖) (hgap s hs) (by nlinarith only [hm] :
        |G s - Q s| ≤ ((2 * A * Delta) * K) * Real.exp (-beta s * ‖z.2‖ ^ 2))
    dsimp only [W, psi]
    nlinarith only [hw]
  have hvalue (s : ℝ) (hs : s ∈ Icc 0 t) : W * |Q s| ≤ A ^ 2 * (psi s * K) := by
    have h := gain_toReal_le_gaussian_with_base
      (q := g s) (A := A) (b := b) (eta := beta s)
      (hg.comp measurable_prodMk_left) hb hA (hbase s hs) (sourceG s hs)
      (freeTransport (s-t) z).1 z.2
    have hw := weighted_gaussian_of_gap (mul_nonneg (sq_nonneg A) hK)
      (sq_nonneg ‖z.2‖) (hgap s hs) (by nlinarith only [h] :
        Q s ≤ (A ^ 2 * K) * Real.exp (-beta s * ‖z.2‖ ^ 2))
    rw [abs_of_nonneg (show 0 ≤ Q s from ENNReal.toReal_nonneg)]
    dsimp only [W, psi]
    nlinarith only [hw]
  have hiFinite : initial (freeTransport (-t) z) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (initialBound _)
  have haBound : a ≤ A0 * Real.exp (-beta 0 * ‖z.2‖ ^ 2) := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (initialBound (freeTransport (-t) z))
    simpa only [a, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), freeTransport_velocity] using h
  have hainit : W * |a| ≤ A0 * psi 0 := by
    rw [abs_of_nonneg (show 0 ≤ a from ENNReal.toReal_nonneg)]
    exact weighted_gaussian_of_gap hA0 (sq_nonneg _) (hgap 0 hzero) haBound
  have hraw := weighted_same_initial_flow_stability
    (N := N) (M := M) (G := G) (H := Q) (psi := psi)
    (a := a) (W := W) (K := K) (A := A) (A0 := A0) (Delta := Delta) (t := t)
    ht (Real.exp_nonneg _) hK hDelta hNi hMi hGi hQi
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg)
    (show Continuous psi by dsimp only [psi]; fun_prop) hfreq hainit hgain hvalue
  rw [(physicalFrozenGainLossStep_finite_and_toReal initial f ht z).2,
    (physicalFrozenGainLossStep_finite_and_toReal initial g ht z).2]
  refine hraw.trans ?_
  apply mul_le_mul_of_nonneg_left _ hDelta
  apply add_le_add
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hA0
      simpa only [psi, sub_zero] using
        mul_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt hb hc ht z.2
    · exact mul_le_mul_of_nonneg_left
        (integral_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt hb hc ht z.2)
        (mul_nonneg (by norm_num) hA)
  · exact mul_le_mul_of_nonneg_left
      (integral_mul_timeGaussian_sq_integral_collisionKernel_mul_gaussian_le hb hc ht z.2)
      (sq_nonneg _)

end

end Boltzmann.Kinetic
