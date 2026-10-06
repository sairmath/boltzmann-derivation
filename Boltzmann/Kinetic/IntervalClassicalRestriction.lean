module

public import Boltzmann.Kinetic.IntervalClassicalSolution

/-!
# Same-density restriction of the finite interval-classical solution

The literal closed carrier [0,R] is contained in [0,T] whenever R<=T.
Restricting the actual within-interval characteristic derivative preserves
the same ambient density, initial function and physical collision values.
No masking, outside-time assumption or sign restriction is needed. Empty
negative intervals and the singleton zero interval are retained exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

noncomputable section

/-- Restrict the genuine finite classical solution to a smaller closed
time carrier, keeping its ambient density and initial data unchanged. -/
theorem FiniteIntervalClassicalBoltzmannSolution.restrict_time
    {d : ℕ} {R T : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hRT : R ≤ T) : FiniteIntervalClassicalBoltzmannSolution R initial f := by
  have hsub : paperSolutionTimeInterval R ⊆ paperSolutionTimeInterval T :=
    fun _ hs => ⟨hs.1, hs.2.trans hRT⟩
  refine
    { equation :=
        { collision_finite := fun s hs w => solution.equation.collision_finite s (hsub hs) w
          initial_eq := solution.equation.initial_eq
          characteristic_deriv := ?_ }
      measurable_on_interval := fun s hs => solution.measurable_on_interval s (hsub hs)
      finite_on_interval := fun s hs z => solution.finite_on_interval s (hsub hs) z }
  intro w s hs
  exact (solution.equation.characteristic_deriv w s (hsub hs)).mono hsub

end

end Boltzmann.Kinetic
