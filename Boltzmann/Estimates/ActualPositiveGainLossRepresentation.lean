module

public import Boltzmann.Estimates.CollisionGainLossCharacteristicContinuity
public import Boltzmann.Estimates.FrozenGainLossFlow
public import Boltzmann.Estimates.SameRepresentativeClassical

/-!
# Exact positive gain-loss representation of the same actual mild density

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual gain-minus-loss equation (1.13) and characteristic
formula (A.6). The attenuation formula below is an exactly proved
re-expression of this equation, not a replacement collision definition.

The specified density, its physical certificates and initial datum stay
fixed. Separate actual gain/frequency finiteness and continuity are
derived before the scalar integrating-factor theorem. The incoming
density is finite BEFORE loss factorization and exact real conversion.
The existing same-density mild-to-classical bridge supplies the genuine
characteristic derivative. No attenuation identity, desired coefficient
regularity or time integrability is an added premise.

The true nonnegative real expression has an exact ofReal bridge back to
the same finite density, so there is no clipping of a signed iterate.
This proves a representation of the existing solution, not existence
or convergence of a new iteration, or everywhere spatial differentiability.
All admitted times, including zero and the singleton horizon, remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- The SAME actual mild density obeys the literal attenuated gain-loss
formula along every characteristic. All scalar comparison hypotheses
are proved from its already specified physical and regularity fields. -/
theorem IntervalMildBoltzmannSolution.eq_frozenGainLossFlow_of_pointwise_gaussian
    {d : ℕ} {T A b : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d} (solution : IntervalMildBoltzmannSolution T initial f)
    (hT : 0 ≤ T)
    (hf : ∀ s ∈ paperSolutionTimeInterval T, Measurable (f s))
    (hb : 0 < b)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    {K : Boltzmann.Velocity d → ℝ≥0}
    (spatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith (K v) (fun x : Boltzmann.Position d ↦ (f s (x, v)).toReal))
    (time : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (w : Boltzmann.PhasePoint d) {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    (f t (freeTransport t w)).toReal =
      frozenGainLossFlow (initial w).toReal
        (fun s ↦ (collisionLossFrequency (f s) (freeTransport s w).1 w.2).toReal)
        (fun s ↦ (collisionGain (f s) (freeTransport s w).1 w.2).toReal) t := by
  have hcoeff := continuousOn_collisionGain_and_lossFrequency_of_pointwise_gaussian
    hf hb source spatial time w
  have classical := solution.to_finiteIntervalClassical_of_pointwise_gaussian
    hf hb source spatial time
  have hder : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun r : ℝ ↦ (f r (freeTransport r w)).toReal)
        ((collisionGain (f s) (freeTransport s w).1 w.2).toReal -
          (collisionLossFrequency (f s) (freeTransport s w).1 w.2).toReal *
            (f s (freeTransport s w)).toReal) (Icc 0 T) s := by
    intro s hs
    have h := classical.equation.characteristic_deriv w s hs
    have hloss := collisionLoss_eq_density_mul_frequency
      (freeTransport s w).1 (freeTransport s w).2
      (classical.finite_on_interval s hs (freeTransport s w))
    rw [collisionOperator, hloss, ENNReal.toReal_mul] at h
    simpa only [Prod.mk.eta, freeTransport, paperSolutionTimeInterval, mul_comm] using h
  have hinit : (f 0 (freeTransport 0 w)).toReal = (initial w).toReal := by
    rw [freeTransport_zero, solution.initial_eq]
  exact eq_frozenGainLossFlow_of_hasDerivWithinAt hT hcoeff.2.2 hcoeff.2.1
    (time w) hder hinit ht

/-- The literal attenuation expression is nonnegative and packages exactly
as the SAME actual density. Pointwise density finiteness precedes the
real inverse, and no signed iterate is silently clipped to nonnegativity. -/
theorem IntervalMildBoltzmannSolution.nonneg_and_ofReal_frozenGainLossFlow_eq_of_pointwise_gaussian
    {d : ℕ} {T A b : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d} (solution : IntervalMildBoltzmannSolution T initial f)
    (hT : 0 ≤ T)
    (hf : ∀ s ∈ paperSolutionTimeInterval T, Measurable (f s))
    (hb : 0 < b)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    {K : Boltzmann.Velocity d → ℝ≥0}
    (spatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith (K v) (fun x : Boltzmann.Position d ↦ (f s (x, v)).toReal))
    (time : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (w : Boltzmann.PhasePoint d) {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    let P := frozenGainLossFlow (initial w).toReal
      (fun s ↦ (collisionLossFrequency (f s) (freeTransport s w).1 w.2).toReal)
      (fun s ↦ (collisionGain (f s) (freeTransport s w).1 w.2).toReal) t
    0 ≤ P ∧ ENNReal.ofReal P = f t (freeTransport t w) := by
  dsimp only
  have h := solution.eq_frozenGainLossFlow_of_pointwise_gaussian
    hT hf hb source spatial time w ht
  have hfinite : f t (freeTransport t w) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (source t ht (freeTransport t w))
  rw [← h]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfinite⟩

end

end Boltzmann.Kinetic
