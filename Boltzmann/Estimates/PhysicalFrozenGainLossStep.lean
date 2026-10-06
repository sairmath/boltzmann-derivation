module

public import Boltzmann.Estimates.ActualPositiveGainLossRepresentation

/-!
# The physical positive frozen gain-loss step

Source: locked paper, complete printed pages 5--7 and 188--189,
equation (1.13) and characteristic formula (A.6). This is a constructed
implementation step with a proved exact bridge to the physical equation,
not a replacement paper definition or an existence theorem.

The output is evaluated at the final physical point z. Its initial point
is freeTransport (-t) z, and the actual coefficients are sampled at
freeTransport (s-t) z. The full physical gain and loss frequency remain.
For nonnegative times the literal real expression is nonnegative before
ofReal packaging; the exact real inverse is proved, not silently clipped.
The initial ENNReal value is recovered only with its explicit finiteness.
An existing admitted actual mild solution is a fixed point of this step
under its already specified regularity fields. This does not construct
an iteration invariant, convergence, or everywhere spatial derivatives.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ}

/-- The literal real attenuation step at the FINAL physical point.
The initial value and every coefficient follow the same characteristic. -/
def physicalFrozenGainLossStepReal (initial : NonnegativePhaseDensity d)
    (f : TimeDependentDensity d) (t : ℝ) (z : PhasePoint d) : ℝ :=
  frozenGainLossFlow (initial (freeTransport (-t) z)).toReal
    (fun s ↦ (collisionLossFrequency (f s) (freeTransport (s-t) z).1 z.2).toReal)
    (fun s ↦ (collisionGain (f s) (freeTransport (s-t) z).1 z.2).toReal) t

/-- The nonnegative-density representation of the physical frozen step.
Its exact real inverse on nonnegative times is proved below. -/
def physicalFrozenGainLossStep (initial : NonnegativePhaseDensity d)
    (f : TimeDependentDensity d) (t : ℝ) : NonnegativePhaseDensity d :=
  fun z ↦ ENNReal.ofReal (physicalFrozenGainLossStepReal initial f t z)

/-- Actual nonnegative gain and initial real value make the literal
expression nonnegative. No sign is manufactured by its packaging. -/
theorem physicalFrozenGainLossStepReal_nonneg
    (initial : NonnegativePhaseDensity d) (f : TimeDependentDensity d)
    {t : ℝ} (ht : 0 ≤ t) (z : PhasePoint d) :
    0 ≤ physicalFrozenGainLossStepReal initial f t z :=
  frozenGainLossFlow_nonneg ENNReal.toReal_nonneg
    (fun _ _ ↦ ENNReal.toReal_nonneg) ⟨ht, le_rfl⟩

/-- The packaged density is finite and has exactly the original real
attenuation value, on every nonnegative time. -/
theorem physicalFrozenGainLossStep_finite_and_toReal
    (initial : NonnegativePhaseDensity d) (f : TimeDependentDensity d)
    {t : ℝ} (ht : 0 ≤ t) (z : PhasePoint d) :
    physicalFrozenGainLossStep initial f t z ≠ ⊤ ∧
      (physicalFrozenGainLossStep initial f t z).toReal =
        physicalFrozenGainLossStepReal initial f t z := by
  exact ⟨ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (physicalFrozenGainLossStepReal_nonneg initial f ht z)⟩

/-- Zero time recovers the literal initial density at a finite initial
point. No equality involving an infinite value is inferred from toReal. -/
theorem physicalFrozenGainLossStep_zero
    (initial : NonnegativePhaseDensity d) (f : TimeDependentDensity d)
    (z : PhasePoint d) (hfinite : initial z ≠ ⊤) :
    physicalFrozenGainLossStep initial f 0 z = initial z := by
  simp only [physicalFrozenGainLossStep, physicalFrozenGainLossStepReal,
    neg_zero, freeTransport_zero, frozenGainLossFlow_zero, ENNReal.ofReal_toReal hfinite]

/-- The SAME actual mild solution is a fixed point at every admitted
physical point. This is an exact representation bridge, not construction
of a fixed point or an assumption of the desired attenuation identity. -/
theorem IntervalMildBoltzmannSolution.physicalFrozenGainLossStep_eq
    {T A b : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d} (solution : IntervalMildBoltzmannSolution T initial f)
    (hT : 0 ≤ T)
    (hf : ∀ s ∈ paperSolutionTimeInterval T, Measurable (f s))
    (hb : 0 < b)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    {K : Velocity d → ℝ≥0}
    (spatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      LipschitzWith (K v) (fun x : Position d ↦ (f s (x, v)).toReal))
    (time : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) (z : PhasePoint d) :
    physicalFrozenGainLossStep initial f t z = f t z := by
  have h := (solution.nonneg_and_ofReal_frozenGainLossFlow_eq_of_pointwise_gaussian
    hT hf hb source spatial time (freeTransport (-t) z) ht).2
  simpa only [physicalFrozenGainLossStep, physicalFrozenGainLossStepReal,
    ← freeTransport_add, add_neg_cancel, freeTransport_zero,
    freeTransport_velocity, sub_eq_add_neg] using h

end

end Boltzmann.Kinetic
