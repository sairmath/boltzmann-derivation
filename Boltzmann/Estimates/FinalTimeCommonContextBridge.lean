module

public import Boltzmann.Estimates.FinalTimeRepresentationBridge
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates

/-!
# Final-time representation for a common main-estimate context

This is the representation-neutral analogue of the existing legacy-context
bridge.  It changes no parameter, time, or carrier: the displayed
`tau = t / L` identity identifies the common context's terminal layer time
with exactly the supplied nonnegative time.  Definition 1.6(1), equation
(1.30), printed page 13 is the direct source.  Equation (1.30) also displays
the interval subdivision; this theorem proves only the conditional terminal-
time equality and does not prove that subdivision.  It assumes the width
identity; it does not choose `L`, construct a positive width or context,
prove the identity, cover zero time, build a family, or introduce any
enumeration representation or reverse bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Molecule
open scoped NNReal

/-- Equation (1.30)'s width identity identifies the common context's selected
terminal time with the real cast of the supplied nonnegative time. -/
theorem MainEstimateCommonContext.selectedTime_eq_of_tau_eq_div
    {d : ℕ} (ctx : MainEstimateCommonContext d) (t : ℝ≥0)
    (htau : ctx.parameters.tau.1 =
      t / (ctx.layerCount : ℝ≥0)) :
    ctx.time ctx.layerCount = (t : ℝ) := by
  change ((ctx.parameters.finalTime : ℝ≥0) : ℝ) = (t : ℝ)
  exact_mod_cast
    ctx.parameters.finalTime_eq_of_tau_eq_div t htau

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.MainEstimateCommonContext.selectedTime_eq_of_tau_eq_div
