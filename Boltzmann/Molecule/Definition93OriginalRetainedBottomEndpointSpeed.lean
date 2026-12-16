module

public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Supplied original fixed-bottom speeds from a nonzero retained functional

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, a necessary support implication for the original
retained-bottom source used in the outgoing orientation.

One Q-nonzero state satisfying the ACTUAL source's fixed-bottom readback
bounds every supplied original fixed-bottom velocity simultaneously.
The support assumption concerns Q on the full ORIGINAL edge/time carrier;
no ambient almost-everywhere statement is restricted to a singular source.

The argument requires no separate measurability or integrability premise:
a nonzero total Bochner integral already supplies a frequent nonzero set.
It applies in particular to the measurable tests used by the source gains.
The schedule, path, all dimensions, real radii, C/O kinds and original
fixed-bottom carrier remain unchanged, including empty subcarriers and
any other original ends. No speed bound for fixed TOP parameters, finite
source mass, two-atom shape, normalization or physical Delta is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalRetainedBottomEndpointSpeed

open MeasureTheory RetainedFixedBottomDisintegration

/-- Original nonzero-Q velocity support forces every supplied fixed-bottom
speed bound whenever the actual retained signed functional is nonzero.
The same actual-source witness proves all coordinates, without L1 input. -/
theorem fixed_bottom_speeds_of_integral_ne_zero
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedBottomPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (R : ℝ)
    (support : ∀ state, Q state ≠ 0 →
      ∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ R)
    (nonzero : (∫ state, Q state
      ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≠ 0) :
    ∀ edge : FixedBottomEdge M, ‖(fixed edge).2‖ ≤ R := by
  have often := frequently_ae_ne_zero_of_integral_ne_zero nonzero
  have readback := retainedFixedBottomKernel_ae_readback
    schedule hpath presentations epsilon fixed
  obtain ⟨state, qNonzero, fixedReadback⟩ := (often.and_eventually readback).exists
  intro edge
  have phaseRead := congrFun fixedReadback edge
  change state.1 edge.val.val = fixed edge at phaseRead
  simpa only [phaseRead] using support state qNonzero edge.val.val

end Boltzmann.Molecule.OriginalRetainedBottomEndpointSpeed
