module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalIntegralTsum
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRegularPairTailFinite

/-!
# The regular slice-integral boundary from termwise integrability alone

This is the regular twin of the error slice-integral constructor.  The
selected-coordinate `L1` boundary of the regular pair terms over a discarded
complement fiber has three fields: countability of the fiber, termwise Bochner
integrability, and summability of the selected-coordinate norms.

The fiber is finite, by
`definition510Equation517PhysicalRegularDiscardedComplementFiber_finite`, which
is proved with no support, coverage, or realization premise.  Both the
countability field and the norm-summability field therefore follow, and only
termwise integrability is a genuine analytic input.

The finiteness result already existed, but was private to the module proving
the regular pair-class finiteness, where it appeared only as a local instance
for one fiber of a placement.  Its error twin in the same module was public.
Making the regular one public is a visibility change: the statement and its
proof are untouched, and nothing mathematical is added by it.

This is a removal of two hypotheses, not a change of shape.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-- Construct the regular slice-integral boundary from termwise integrability.

Countability of the discarded-complement fiber and summability of the
selected-coordinate norms are proved from finiteness of that fiber. -/
theorem Definition538PhysicalRegularComplementFiberSliceIntegralBoundary.of_termIntegrable
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    {pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N)}
    {retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters}
    {density : Definition51FullConfiguration d N → ℝ}
    {retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1)}
    (term_integrable : ∀ fiber,
      Integrable
        (definition538PhysicalRegularComplementFiberSliceTerm pairOperators
          retained density retainedConfiguration fiber)) :
    Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
      pairOperators retained density retainedConfiguration := by
  letI : Finite
      (Definition510Equation517PhysicalRegularDiscardedComplementFiber
        retained) :=
    definition510Equation517PhysicalRegularDiscardedComplementFiber_finite
      retained
  exact
    { fiber_countable := Finite.to_countable
      term_integrable := term_integrable
      integral_norm_summable := Summable.of_finite }

end

end Boltzmann.HardSphere
