module

public import Boltzmann.Estimates.PhysicalCollisionTimePositionContinuity
public import Boltzmann.Estimates.PhysicalFrozenGainLossStep

/-!
# The actual physical fixed point satisfies the characteristic equation

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the literal collision equation (1.13) and its Duhamel form (A.6).
This is the REVERSE direction from the actual positive physical fixed
point, not the existing mild-solution-to-fixed-point representation.

The specified density's positive-base Gaussian cap gives actual density
and physical collision finiteness. Separate gain/frequency continuity is
derived from their own full product integrals, with real integrability
proved before the identities. Along an actual characteristic the frozen
step is exactly the existing scalar flow with fixed coefficient functions.
Its genuine integrating-factor FTC gives the closed-interval derivative.
The incoming density is finite before the exact loss factorization.

Actual characteristic collision continuity then gives time integrability
BEFORE the existing classical-to-mild FTC theorem is applied. Both the
finite interval-classical interpretation and the actual interval-local
mild identity hold for the SAME specified q and original initial density.
Initial finiteness is explicit solely to recover the ENN initial value;
an infinite initial value cannot be recovered from its real projection.

This does not construct another density, prove a spatial derivative or
ordinary Bol bound, or identify unspecified weak solution conventions.
Only the closed physical interval is used, including T=0 and endpoints;
no outside-time collision finiteness, equation or continuity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- An actual physical fixed point with the proved-style Gaussian and
joint time-position regularity satisfies both the genuine characteristic
ODE and its closed-time mild consequence. No equation or time-integral
assumption is a premise. -/
theorem finiteIntervalClassical_and_intervalMild_of_physicalFixedPoint
    {d : ℕ} {T A b : ℝ} {initial : NonnegativePhaseDensity d}
    {q : TimeDependentDensity d}
    (hT : 0 ≤ T)
    (hq : Measurable (fun p : ℝ × PhasePoint d => q p.1 p.2))
    (hb : 0 < b)
    (source : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hcontinuity : ∀ v : Velocity d,
      ContinuousOn (fun p : ℝ × Position d => (q p.1 (p.2,v)).toReal)
        ((Icc 0 T) ×ˢ (univ : Set (Position d))))
    (initialFinite : ∀ z : PhasePoint d, initial z ≠ ⊤)
    (fixedPoint : ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
      physicalFrozenGainLossStep initial q t z = q t z) :
    FiniteIntervalClassicalBoltzmannSolution T initial q ∧
      IntervalMildBoltzmannSolution T initial q := by
  have hslice (s : ℝ) : Measurable (q s) := hq.comp measurable_prodMk_left
  have hfinite (s : ℝ) (hs : s ∈ Icc 0 T) (z : PhasePoint d) : q s z ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (source s hs z)
  have finite : IntervalCollisionIntegralsFinite T q := fun s hs z =>
    collisionIntegralsFinite_of_pointwise_gaussian A hb z.1
      (fun u => source s hs (z.1,u)) z.2
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hinitial : q 0 = initial := by
    funext z
    exact (fixedPoint 0 hzero z).symm.trans
      (physicalFrozenGainLossStep_zero initial q z (initialFinite z))
  have hphysical (w : PhasePoint d) (s : ℝ) (hs : s ∈ Icc 0 T) :
      collisionOperator (q s) (freeTransport s w).1 (freeTransport s w).2
          (finite s hs (freeTransport s w)) =
        (collisionGain (q s) (freeTransport s w).1 w.2).toReal -
          (collisionLossFrequency (q s) (freeTransport s w).1 w.2).toReal *
            (q s (freeTransport s w)).toReal := by
    rw [collisionOperator, collisionLoss_eq_density_mul_frequency
      (freeTransport s w).1 (freeTransport s w).2 (hfinite s hs (freeTransport s w)),
      ENNReal.toReal_mul]
    simp only [freeTransport, mul_comm]
  have hcoeff (w : PhasePoint d) :
      ContinuousOn (fun s : ℝ =>
        (collisionLossFrequency (q s) (freeTransport s w).1 w.2).toReal) (Icc 0 T) ∧
      ContinuousOn (fun s : ℝ =>
        (collisionGain (q s) (freeTransport s w).1 w.2).toReal) (Icc 0 T) ∧
      ContinuousOn (fun s : ℝ => (q s (freeTransport s w)).toReal) (Icc 0 T) := by
    have h := continuousOn_time_position_collisionGain_and_lossFrequency_of_pointwise_gaussian
      hq hb source hcontinuity w.2
    have hcurve : Continuous (fun s : ℝ => (s, (freeTransport s w).1)) := by
      unfold freeTransport
      fun_prop
    have hmap : MapsTo (fun s : ℝ => (s, (freeTransport s w).1))
        (Icc 0 T) ((Icc 0 T) ×ˢ (univ : Set (Position d))) :=
      fun s hs => ⟨hs, mem_univ _⟩
    refine ⟨h.2.2.comp hcurve.continuousOn hmap, h.2.1.comp hcurve.continuousOn hmap, ?_⟩
    simpa only [Function.comp_def, freeTransport] using
      (hcontinuity w.2).comp hcurve.continuousOn hmap
  have hflow (w : PhasePoint d) (s : ℝ) (hs : s ∈ Icc 0 T) :
      (q s (freeTransport s w)).toReal =
        frozenGainLossFlow (initial w).toReal
          (fun r => (collisionLossFrequency (q r) (freeTransport r w).1 w.2).toReal)
          (fun r => (collisionGain (q r) (freeTransport r w).1 w.2).toReal) s := by
    rw [← fixedPoint s hs (freeTransport s w),
      (physicalFrozenGainLossStep_finite_and_toReal initial q hs.1 (freeTransport s w)).2]
    simp only [physicalFrozenGainLossStepReal, ← freeTransport_add, neg_add_cancel,
      sub_add_cancel, freeTransport_zero, freeTransport_velocity]
  have equation : IntervalClassicalBoltzmannSolution T initial q := by
    refine ⟨finite, hinitial, ?_⟩
    intro w s hs
    have h := (frozenGainLossFlow_hasDerivWithinAt (initial w).toReal
      (hcoeff w).1 (hcoeff w).2.1 hs).congr_of_mem
        (f₁ := fun r : ℝ => (q r (freeTransport r w)).toReal)
        (fun r hr => hflow w r hr) hs
    rw [← hflow w s hs] at h
    exact h.congr_deriv (hphysical w s hs).symm
  have hcollision : ∀ w : PhasePoint d,
      ContinuousOn (intervalCharacteristicCollision T q finite w) (paperSolutionTimeInterval T) := by
    intro w
    have h := (hcoeff w).2.1.sub ((hcoeff w).1.mul (hcoeff w).2.2)
    apply h.congr
    intro s hs
    rw [intervalCharacteristicCollision, intervalCollisionOperator_of_mem T q finite s hs]
    exact hphysical w s hs
  have hL1 (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (z : PhasePoint d) :
      IntervalIntegrable (intervalDuhamelIntegrand T q finite t z) volume 0 t :=
    intervalDuhamelIntegrand_intervalIntegrable_of_characteristicContinuous
      T q finite hcollision t ht z
  refine ⟨⟨equation, fun s _hs => hslice s, hfinite⟩, ?_⟩
  exact IntervalMildBoltzmannSolution.of_intervalClassical equation hL1

end

end Boltzmann.Kinetic
