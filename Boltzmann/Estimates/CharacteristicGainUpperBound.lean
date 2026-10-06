module

public import Boltzmann.Estimates.FixedVelocityDuhamelIntegrability

/-!
# Original characteristic upper bound from actual gain

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual collision equation (1.13) and Duhamel formula (A.6).
The preceding gain/loss argument first proves actual time integrability
along the fixed original characteristic. Only then is the existing FTC
used. Actual nonnegative loss is discarded in the proved Duhamel integral,
and the finite gain bound yields exactly elapsed time times that gain bound.

The original solution and its finite values are unchanged. No incoming
pointwise Gaussian cap, desired time integrability, one-sided derivative
shortcut, ordinary norm bound, or fixed-velocity AE specialization is
assumed. The target belongs to the literal physical closed interval;
zero elapsed time and a singleton physical interval are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- After genuine gain/loss time integrability, dropping only the actual
nonnegative loss yields a real upper bound for the original density. -/
theorem FiniteIntervalClassicalBoltzmannSolution.toReal_le_transport_add_time_mul_gain_of_ae_gain_loss_bound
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
    (f t z).toReal ≤ (transportDensity t initial z).toReal + t * G.toReal := by
  have hI := solution.intervalIntegrable_duhamel_of_ae_gain_loss_bound t ht z hG hL hgain hloss
  have hupper : ∀ᵐ s : ℝ ∂volume.restrict (uIoc 0 t),
      intervalDuhamelIntegrand T f solution.equation.collision_finite t z s ≤ G.toReal := by
    filter_upwards [hgain,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_uIoc] with s hg hs
    rw [uIoc_of_le ht.1] at hs
    have hsT : s ∈ paperSolutionTimeInterval T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hrealGain := ENNReal.toReal_mono hG hg
    rw [intervalDuhamelIntegrand,
      intervalCollisionOperator_of_mem T f solution.equation.collision_finite s hsT,
      collisionOperator]
    change (collisionGain (f s) (freeTransport (s - t) z).1 z.2).toReal -
      (collisionLoss (f s) (freeTransport (s - t) z).1 z.2).toReal ≤ G.toReal
    exact (sub_le_self _ ENNReal.toReal_nonneg).trans hrealGain
  have hmono :
      (∫ s in (0 : ℝ)..t,
        intervalDuhamelIntegrand T f solution.equation.collision_finite t z s) ≤
      ∫ _s in (0 : ℝ)..t, G.toReal := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    apply MeasureTheory.integral_mono_ae hI.1
      (intervalIntegrable_const : IntervalIntegrable (fun _s : ℝ ↦ G.toReal) volume 0 t).1
    rw [uIoc_of_le ht.1] at hupper
    filter_upwards [hupper] with s hs
    exact hs
  rw [solution.equation.duhamel_of_intervalIntegrable t ht z hI]
  apply add_le_add le_rfl
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono

/-- The same upper bound for the actual nonnegative density. The original
finite value is identified before converting the proved real inequality;
no new representative or incoming Maxwellian bound is introduced. -/
theorem FiniteIntervalClassicalBoltzmannSolution.le_transport_add_time_mul_gain_of_ae_gain_loss_bound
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
    f t z ≤ transportDensity t initial z + ENNReal.ofReal t * G := by
  have hreal := solution.toReal_le_transport_add_time_mul_gain_of_ae_gain_loss_bound
    t ht z hG hL hgain hloss
  calc
    f t z = ENNReal.ofReal (f t z).toReal := (solution.ofReal_toReal t ht z).symm
    _ ≤ ENNReal.ofReal ((transportDensity t initial z).toReal + t * G.toReal) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (transportDensity t initial z).toReal + ENNReal.ofReal t * G := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg ht.1 ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul ht.1, ENNReal.ofReal_toReal hG]
    _ ≤ _ := add_le_add ENNReal.ofReal_toReal_le le_rfl

end

end Boltzmann.Kinetic
