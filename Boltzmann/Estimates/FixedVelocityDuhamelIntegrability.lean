module

public import Boltzmann.Estimates.IntervalDuhamelAE

/-!
# Actual characteristic time integrability from separate gain and loss bounds

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the physical collision operator (1.13) and Duhamel formula (A.6).
The original finite interval-classical solution is retained. Its actual
characteristic density is continuous on the compact physical interval,
and consequently has a finite real upper bound on each fixed characteristic.

A finite AE-time bound on the actual gain, together with an actual loss
bound linear in this incoming density with finite coefficient, therefore
dominates the absolute real collision operator by a finite constant.
The density's physical finiteness and the finite loss coefficient are used
before converting that product to real values. Genuine joint collision
measurability then proves time integrability BEFORE the existing FTC is used.

No incoming pointwise Gaussian bound, collision time continuity, desired
integrability, one-sided-derivative integrability shortcut, exceptional
velocity upgrade, or modification of the original density is used.
The unordered half-open integration interval is explicit; admitted target
times include zero, and the physical interval may be a singleton.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Finite actual gain and loss-frequency envelopes, holding at AE time
along one fixed original characteristic, imply genuine time integrability.
The incoming real density bound is derived from compact characteristic
continuity, not supplied as a pointwise Maxwellian premise. -/
theorem FiniteIntervalClassicalBoltzmannSolution.intervalIntegrable_duhamel_of_ae_gain_loss_bound
    {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d)
    {G L : ℝ≥0∞} (hG : G ≠ ⊤) (hL : L ≠ ⊤)
    (hgain : ∀ᵐ s : ℝ ∂volume.restrict (uIoc 0 t),
      collisionGain (f s) (freeTransport (s - t) z).1 z.2 ≤ G)
    (hloss : ∀ᵐ s : ℝ ∂volume.restrict (uIoc 0 t),
      collisionLoss (f s) (freeTransport (s - t) z).1 z.2 ≤
        f s (freeTransport (s - t) z) * L) :
    IntervalIntegrable
      (intervalDuhamelIntegrand T f solution.equation.collision_finite t z) volume 0 t := by
  have hc : ContinuousOn (fun s : ℝ ↦ (f s (freeTransport (s - t) z)).toReal)
      (Icc 0 T) := by
    simpa only [← freeTransport_add, sub_eq_add_neg, paperSolutionTimeInterval] using
      solution.equation.characteristic_continuousOn (freeTransport (-t) z)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
  have hbound (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      (f s (freeTransport (s - t) z)).toReal ≤ M :=
    hM (mem_image_of_mem _ hs)
  have hmeas : Measurable
      (intervalDuhamelIntegrand T f solution.equation.collision_finite t z) :=
    (solution.measurable_jointIntervalDuhamelIntegrand t).comp
      (measurable_id.prodMk measurable_const)
  rw [intervalIntegrable_iff]
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ G.toReal + L.toReal * M)
      volume 0 t := intervalIntegrable_const
  apply (intervalIntegrable_iff.mp hconst).mono' hmeas.aestronglyMeasurable
  filter_upwards [hgain, hloss,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_uIoc] with s hg hl hs
  rw [uIoc_of_le ht.1] at hs
  have hsT : s ∈ paperSolutionTimeInterval T := ⟨hs.1.le, hs.2.trans ht.2⟩
  have hrealGain : (collisionGain (f s) (freeTransport (s - t) z).1 z.2).toReal ≤
      G.toReal := ENNReal.toReal_mono hG hg
  have hproduct : f s (freeTransport (s - t) z) * L ≠ ⊤ :=
    ENNReal.mul_ne_top (solution.finite_on_interval s hsT _) hL
  have hrealLoss := ENNReal.toReal_mono hproduct hl
  rw [ENNReal.toReal_mul] at hrealLoss
  have hboundedLoss : (collisionLoss (f s) (freeTransport (s - t) z).1 z.2).toReal ≤
      L.toReal * M := by
    apply hrealLoss.trans
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hbound s hsT) (ENNReal.toReal_nonneg : 0 ≤ L.toReal)
  rw [intervalDuhamelIntegrand,
    intervalCollisionOperator_of_mem T f solution.equation.collision_finite s hsT,
    collisionOperator, Real.norm_eq_abs]
  change |(collisionGain (f s) (freeTransport (s - t) z).1 z.2).toReal -
      (collisionLoss (f s) (freeTransport (s - t) z).1 z.2).toReal| ≤
    G.toReal + L.toReal * M
  have hgain0 : 0 ≤ (collisionGain (f s) (freeTransport (s - t) z).1 z.2).toReal :=
    ENNReal.toReal_nonneg
  have hloss0 : 0 ≤ (collisionLoss (f s) (freeTransport (s - t) z).1 z.2).toReal :=
    ENNReal.toReal_nonneg
  apply (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩ :
    |(collisionGain (f s) (freeTransport (s - t) z).1 z.2).toReal -
      (collisionLoss (f s) (freeTransport (s - t) z).1 z.2).toReal| ≤
        (collisionGain (f s) (freeTransport (s - t) z).1 z.2).toReal +
          (collisionLoss (f s) (freeTransport (s - t) z).1 z.2).toReal).trans
  exact add_le_add hrealGain hboundedLoss

/-- The actual original Duhamel equality follows only after the preceding
gain/loss argument has proved its time-integrability premise. -/
theorem FiniteIntervalClassicalBoltzmannSolution.duhamel_of_ae_gain_loss_bound
    {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d)
    {G L : ℝ≥0∞} (hG : G ≠ ⊤) (hL : L ≠ ⊤)
    (hgain : ∀ᵐ s : ℝ ∂volume.restrict (uIoc 0 t),
      collisionGain (f s) (freeTransport (s - t) z).1 z.2 ≤ G)
    (hloss : ∀ᵐ s : ℝ ∂volume.restrict (uIoc 0 t),
      collisionLoss (f s) (freeTransport (s - t) z).1 z.2 ≤
        f s (freeTransport (s - t) z) * L) :
    (f t z).toReal = (transportDensity t initial z).toReal +
      ∫ s in (0 : ℝ)..t,
        intervalDuhamelIntegrand T f solution.equation.collision_finite t z s :=
  solution.equation.duhamel_of_intervalIntegrable t ht z
    (solution.intervalIntegrable_duhamel_of_ae_gain_loss_bound t ht z hG hL hgain hloss)

end

end Boltzmann.Kinetic
