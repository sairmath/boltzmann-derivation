module

public import Boltzmann.Estimates.PhysicalFrozenGainLossStep
public import Boltzmann.Estimates.CollisionGainLossParameterizedDerivative

/-!
# Joint measurability of the actual physical frozen step

Source context: locked paper, complete pages 5--7 and 188--189, the
physical gain/loss equation (1.13) and characteristic formula (A.6).
The literal frozen step keeps the final phase point, the backward initial
point, and every actual coefficient on the same characteristic.

An exact signed-interval indicator argument proves measurability with
parameter-dependent integration endpoints. It is applied separately to
the frequency primitive and the outer attenuated gain integral. The
physical frequency/gain families are the existing extended integrals.
This theorem asserts measurability ONLY: a measurable totalized Bochner
integral is not thereby integrable, nor a physical real coefficient finite.
There is no Gaussian, time continuity, velocity continuity, derivative,
iteration invariant, convergence, or existence claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set
open scoped Interval ENNReal

private theorem measurable_setIntegral_Ioc_with_endpoints
    {Ω : Type*} [MeasurableSpace Ω] {F : Ω × ℝ → ℝ} {a b : Ω → ℝ}
    (hF : Measurable F) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p => ∫ r in Ioc (a p) (b p), F (p, r)) := by
  let S : Set (Ω × ℝ) := {p | a p.1 < p.2 ∧ p.2 ≤ b p.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hm := ((hF.indicator hS).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))).measurable
  have heq : (fun p => ∫ r : ℝ, S.indicator F (p, r)) =
      (fun p => ∫ r in Ioc (a p) (b p), F (p, r)) := by
    funext p
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
  rwa [heq] at hm

private theorem measurable_intervalIntegral_with_endpoints
    {Ω : Type*} [MeasurableSpace Ω] {F : Ω × ℝ → ℝ} {a b : Ω → ℝ}
    (hF : Measurable F) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p => ∫ r in (a p)..(b p), F (p, r)) := by
  exact (measurable_setIntegral_Ioc_with_endpoints hF ha hb).sub
    (measurable_setIntegral_Ioc_with_endpoints hF hb ha)

/-- The literal real physical frozen step is jointly measurable in ambient
time and phase. No finiteness or integrability is inferred from this fact. -/
theorem measurable_physicalFrozenGainLossStepReal
    {d : ℕ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (hInitial : Measurable initial)
    (hf : Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2)) :
    Measurable (fun p : ℝ × PhasePoint d => physicalFrozenGainLossStepReal initial f p.1 p.2) := by
  let nu := fun p : (ℝ × PhasePoint d) × ℝ =>
    (collisionLossFrequency (f p.2) (freeTransport (p.2 - p.1.1) p.1.2).1 p.1.2.2).toReal
  let gain := fun p : (ℝ × PhasePoint d) × ℝ =>
    (collisionGain (f p.2) (freeTransport (p.2 - p.1.1) p.1.2).1 p.1.2.2).toReal
  have hmap : Measurable (fun p : (ℝ × PhasePoint d) × ℝ =>
      (p.2, freeTransport (p.2 - p.1.1) p.1.2)) := by
    unfold freeTransport
    fun_prop
  have hnu : Measurable nu := by
    simpa only [nu, Function.comp_def, freeTransport_velocity] using
      (measurable_collisionLossFrequency_with_parameter hf).ennreal_toReal.comp hmap
  have hgain : Measurable gain := by
    simpa only [gain, Function.comp_def, freeTransport_velocity] using
      (measurable_collisionGain_with_parameter hf).ennreal_toReal.comp hmap
  have hprimitive : Measurable (fun p : ℝ × PhasePoint d =>
      ∫ r in (0 : ℝ)..p.1, nu (p, r)) :=
    measurable_intervalIntegral_with_endpoints hnu measurable_const measurable_fst
  have htail : Measurable (fun p : (ℝ × PhasePoint d) × ℝ =>
      ∫ r in p.2..p.1.1, nu (p.1, r)) :=
    measurable_intervalIntegral_with_endpoints
      (hnu.comp (measurable_fst.fst.prodMk measurable_snd))
      measurable_snd measurable_fst.fst
  have houter : Measurable (fun p : ℝ × PhasePoint d =>
      ∫ s in (0 : ℝ)..p.1,
        Real.exp (-(∫ r in s..p.1, nu (p, r))) * gain (p, s)) :=
    measurable_intervalIntegral_with_endpoints (htail.neg.exp.mul hgain)
      measurable_const measurable_fst
  have hinitial : Measurable (fun p : ℝ × PhasePoint d =>
      (initial (freeTransport (-p.1) p.2)).toReal) := by
    apply hInitial.ennreal_toReal.comp
    unfold freeTransport
    fun_prop
  exact (hprimitive.neg.exp.mul hinitial).add houter

/-- The packaged nonnegative physical frozen step is jointly measurable,
for the same specified initial datum and input family. -/
theorem measurable_physicalFrozenGainLossStep
    {d : ℕ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (hInitial : Measurable initial)
    (hf : Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2)) :
    Measurable (fun p : ℝ × PhasePoint d => physicalFrozenGainLossStep initial f p.1 p.2) :=
  (measurable_physicalFrozenGainLossStepReal hInitial hf).ennreal_ofReal

end Boltzmann.Kinetic
