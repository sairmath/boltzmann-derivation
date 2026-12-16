module

public import Boltzmann.Estimates.Main

/-!
# The Definition-1.6 final-time representation bridge

Definition 1.6(1) and equation (1.30) first choose a positive integer `L` and
define the layer width by `tau = t_fin / L`.  In
`Proposition325Parameters`, layer `ell` has nonnegative-real time
`ell * tau`, and `finalTime` is the time of layer `L`.  The first theorem below
is the exact conditional algebraic bridge from the equation-(1.30) identity to
`finalTime = t` in `NNReal`.

`MainEstimateContext.time` is the real-valued cast of the same layer time.  The
second theorem transports the first bridge to the selected terminal layer and
identifies that real-valued time with the cast of `t`.

This module does not choose `L`, construct a layer width or context, prove the
identity `tau = t / L`, derive `tau < 1`, prove the interval subdivision also
printed in (1.30), construct a positive-width realization at `t = 0`, or build
a context family or an arbitrary-time conclusion.
-/

@[expose] public section

namespace Boltzmann.Molecule

open scoped NNReal

/-- Equation (1.30)'s width identity identifies the represented final layer
time with the supplied nonnegative final time. -/
theorem Proposition325Parameters.finalTime_eq_of_tau_eq_div
    (parameters : Proposition325Parameters) (t : ℝ≥0)
    (htau : parameters.tau.1 = t / (parameters.L : ℝ≥0)) :
    parameters.finalTime = t := by
  rw [Proposition325Parameters.finalTime,
    Proposition325Parameters.layerTime, htau]
  rw [mul_comm]
  exact div_mul_cancel₀ t (by
    exact_mod_cast (Nat.ne_of_gt parameters.L_positive))

end Boltzmann.Molecule

namespace Boltzmann.Estimates

open Boltzmann.Molecule
open scoped NNReal

/-- The selected terminal time in a main-estimate context is the real cast of
the supplied equation-(1.30) final time. -/
theorem MainEstimateContext.selectedTime_eq_of_tau_eq_div
    {d : ℕ} (ctx : MainEstimateContext d) (t : ℝ≥0)
    (htau : ctx.parameters.tau.1 =
      t / (ctx.layerCount : ℝ≥0)) :
    ctx.time ctx.layerCount = (t : ℝ) := by
  change ((ctx.parameters.finalTime : ℝ≥0) : ℝ) = (t : ℝ)
  exact_mod_cast
    ctx.parameters.finalTime_eq_of_tau_eq_div t htau

end Boltzmann.Estimates
