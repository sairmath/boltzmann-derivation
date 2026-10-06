module

public import Boltzmann.Kinetic.IntervalClassicalSolution

/-!
# Exact time translation of the finite interval-classical solution

The interval-local characteristic interpretation of the actual Cauchy
problem (1.13), locked paper pages 5--7 and 188--189, is stable under
time translation. The translated density is literally f(S+r), with
initial function f S. No masking, selection, time-integrability premise,
outside-interval equation or continuation assertion is introduced.

The old characteristic begins at freeTransport(-S) w. Its value at S+r
is exactly the new characteristic through w at r, by the transport group
law. The actual within-interval chain rule transports its derivative
along r -> S+r. No sign assumption on R is necessary; empty negative
carriers and the zero singleton retain their exact initial equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

noncomputable section

/-- Translate the genuine finite classical solution in time, preserving
the literal ambient density values and using the actual time-S slice
as the initial function on the new closed interval. -/
theorem FiniteIntervalClassicalBoltzmannSolution.shift_time
    {d : ℕ} {S R T : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hS : 0 ≤ S) (hSRT : S+R ≤ T) :
    FiniteIntervalClassicalBoltzmannSolution R (f S) (fun r z => f (S+r) z) := by
  have hmap : Set.MapsTo (fun r : ℝ => S+r)
      (paperSolutionTimeInterval R) (paperSolutionTimeInterval T) :=
    fun _ hr => ⟨add_nonneg hS hr.1, (add_le_add le_rfl hr.2).trans hSRT⟩
  refine
    { equation :=
        { collision_finite := fun r hr w => solution.equation.collision_finite (S+r) (hmap hr) w
          initial_eq := by simp only [add_zero]
          characteristic_deriv := ?_ }
      measurable_on_interval := fun r hr => solution.measurable_on_interval (S+r) (hmap hr)
      finite_on_interval := fun r hr z => solution.finite_on_interval (S+r) (hmap hr) z }
  intro w r hr
  have htransport (u : ℝ) :
      freeTransport (S+u) (freeTransport (-S) w) = freeTransport u w := by
    rw [← freeTransport_add]
    congr 1
    ring
  have hshift : HasDerivWithinAt (fun u : ℝ => S+u) 1
      (paperSolutionTimeInterval R) r :=
    ((hasDerivAt_id' r).const_add S).hasDerivWithinAt
  have hderivative :=
    (solution.equation.characteristic_deriv (freeTransport (-S) w) (S+r) (hmap hr)).comp
      r hshift hmap
  simpa only [Function.comp_def, htransport, mul_one] using hderivative

end

end Boltzmann.Kinetic
