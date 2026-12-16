module

public import Boltzmann.Estimates.PhysicalFrozenGainLossGaussianValue

/-!
# Characteristic continuity of the actual frozen step from time L1

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual gain-minus-loss equation and characteristic formula
(A.6). This supplies temporal regularity for one specified physical step,
not a solution or convergence theorem.

The scalar argument assumes genuine integrability, not continuity, of
the two coefficients. Its loss primitive is continuous, so multiplying
the merely integrable gain by the bounded continuous integrating factor
is legitimate before taking its primitive. No product of arbitrary L1
functions or pointwise derivative of an L1 primitive is inferred.

For the actual physical step, joint density measurability and a uniform
pointwise positive-base Gaussian cap derive both coefficient L1 facts.
The transport group makes these coefficients independent of the target
time along a fixed characteristic. No input time continuity, spatial or
velocity regularity, Gaussian reserve, or initial derivative is assumed.

The initial real value is the fixed totalized value initial(w).toReal;
continuity does not assert recovery of an infinite initial ENNReal value.
Initial finiteness is needed only for the existing exact zero-time ENNReal
recovery theorem, not for any continuity statement below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set
open scoped ENNReal Interval

noncomputable section

private theorem frozenGainLossFlow_eq_integratingFactor_of_intervalIntegrable
    {T : ℝ} (a : ℝ) {nu G : ℝ → ℝ} (hT : 0 ≤ T)
    (hnu : IntervalIntegrable nu volume 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    frozenGainLossFlow a nu G t =
      Real.exp (-(∫ s in (0 : ℝ)..t, nu s)) *
        (a + ∫ s in (0 : ℝ)..t, Real.exp (∫ r in (0 : ℝ)..s, nu r) * G s) := by
  have hprefix (r : ℝ) (hr : r ∈ Icc 0 T) : IntervalIntegrable nu volume 0 r :=
    hnu.mono_set (by
      rw [uIcc_of_le hr.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl hr.2)
  unfold frozenGainLossFlow
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hatten : Real.exp (-(∫ r in s..t, nu r)) =
      Real.exp (-(∫ r in (0 : ℝ)..t, nu r)) *
        Real.exp (∫ r in (0 : ℝ)..s, nu r) := by
    rw [← intervalIntegral.integral_interval_sub_left (hprefix t ht) (hprefix s hsT),
      ← Real.exp_add]
    congr 1
    ring
  simp only [hatten, mul_assoc]

/-- Genuine L1 coefficients already make the literal scalar attenuation
flow continuous on the closed interval. Coefficient continuity and signs
are not needed. The weighted-gain L1 fact is derived before its primitive. -/
theorem frozenGainLossFlow_continuousOn_of_intervalIntegrable
    {T : ℝ} (a : ℝ) {nu G : ℝ → ℝ} (hT : 0 ≤ T)
    (hnu : IntervalIntegrable nu volume 0 T) (hG : IntervalIntegrable G volume 0 T) :
    ContinuousOn (frozenGainLossFlow a nu G) (Icc 0 T) := by
  have hprimitive : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, nu s) (uIcc 0 T) :=
    intervalIntegral.continuousOn_primitive_interval' hnu left_mem_uIcc
  have hweighted : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (∫ r in (0 : ℝ)..s, nu r) * G s) volume 0 T :=
    hG.continuousOn_mul hprimitive.rexp
  have hgainPrimitive : ContinuousOn
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t,
        Real.exp (∫ r in (0 : ℝ)..s, nu r) * G s) (uIcc 0 T) :=
    intervalIntegral.continuousOn_primitive_interval' hweighted left_mem_uIcc
  have hconstant : ContinuousOn (fun _ : ℝ ↦ a) (uIcc 0 T) := continuousOn_const
  have hcontinuous := hprimitive.neg.rexp.mul (hconstant.add hgainPrimitive)
  rw [uIcc_of_le hT] at hcontinuous
  apply hcontinuous.congr
  intro t ht
  exact frozenGainLossFlow_eq_integratingFactor_of_intervalIntegrable a hT hnu ht

/-- The actual real physical step is continuous along every fixed
characteristic under measurable Gaussian data, without input time
continuity. Coefficient L1 is derived at the fixed final point for T. -/
theorem physicalFrozenGainLossStepReal_characteristic_continuousOn_of_pointwise_gaussian
    {d : ℕ} (initial : NonnegativePhaseDensity d) {f : TimeDependentDensity d}
    {T A b : ℝ} (hf : Measurable (fun p : ℝ × PhasePoint d ↦ f p.1 p.2))
    (hT : 0 ≤ T) (hb : 0 < b)
    (source : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (w : PhasePoint d) :
    ContinuousOn (fun t : ℝ ↦
      physicalFrozenGainLossStepReal initial f t (freeTransport t w)) (Icc 0 T) := by
  have hcoeff := physicalFrozenGainLossCoefficients_intervalIntegrable_of_pointwise_gaussian
    hf hT hb source (freeTransport T w)
  have hnu : IntervalIntegrable (fun s : ℝ ↦
      (collisionLossFrequency (f s) (freeTransport s w).1 w.2).toReal) volume 0 T := by
    simpa only [← freeTransport_add, sub_add_cancel, freeTransport_velocity] using hcoeff.2.1
  have hgain : IntervalIntegrable (fun s : ℝ ↦
      (collisionGain (f s) (freeTransport s w).1 w.2).toReal) volume 0 T := by
    simpa only [← freeTransport_add, sub_add_cancel, freeTransport_velocity] using hcoeff.2.2.1
  have hscalar := frozenGainLossFlow_continuousOn_of_intervalIntegrable
    (initial w).toReal hT hnu hgain
  apply hscalar.congr
  intro t _ht
  simp only [physicalFrozenGainLossStepReal, ← freeTransport_add, neg_add_cancel,
    sub_add_cancel, freeTransport_zero, freeTransport_velocity]

/-- The packaged physical step has the same continuous real value on the
entire nonnegative closed interval. The exact inverse is justified by the
existing nonnegativity and finiteness bridge, not by initial finiteness. -/
theorem physicalFrozenGainLossStep_toReal_characteristic_continuousOn_of_pointwise_gaussian
    {d : ℕ} (initial : NonnegativePhaseDensity d) {f : TimeDependentDensity d}
    {T A b : ℝ} (hf : Measurable (fun p : ℝ × PhasePoint d ↦ f p.1 p.2))
    (hT : 0 ≤ T) (hb : 0 < b)
    (source : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (w : PhasePoint d) :
    ContinuousOn (fun t : ℝ ↦
      (physicalFrozenGainLossStep initial f t (freeTransport t w)).toReal) (Icc 0 T) := by
  apply (physicalFrozenGainLossStepReal_characteristic_continuousOn_of_pointwise_gaussian
    initial hf hT hb source w).congr
  intro t ht
  exact (physicalFrozenGainLossStep_finite_and_toReal initial f ht.1 (freeTransport t w)).2

end

end Boltzmann.Kinetic
