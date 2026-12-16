module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalErrorIntegralTsum
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRegularPairTailFinite

/-!
# The error slice-integral boundary from termwise integrability alone

The selected-coordinate `L1` boundary of the signed error terms over a
discarded-complement fiber has three fields: countability of the fiber,
termwise Bochner integrability, and summability of the selected-coordinate
norms.

The fiber is finite, by
`definition510Equation517PhysicalErrorDiscardedComplementFiber_finite`, which
is proved with no premises.  Both the countability field and the
norm-summability field therefore follow, and only termwise integrability is a
genuine analytic input.

This is a removal of two hypotheses, not a change of shape.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-- Construct the error slice-integral boundary from termwise integrability.

Countability of the discarded-complement fiber and summability of the
selected-coordinate norms are proved from finiteness of that fiber. -/
theorem Definition538PhysicalErrorComplementFiberSliceIntegralBoundary.of_termIntegrable
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    {pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N)}
    {retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters}
    {density : Definition51FullConfiguration d N → ℝ}
    {retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1)}
    (term_integrable : ∀ fiber,
      Integrable
        (definition538PhysicalErrorComplementFiberSliceTerm pairOperators
          retained density retainedConfiguration fiber)) :
    Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
      pairOperators retained density retainedConfiguration := by
  letI : Finite
      (Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained) :=
    definition510Equation517PhysicalErrorDiscardedComplementFiber_finite
      retained
  exact
    { fiber_countable := Finite.to_countable
      term_integrable := term_integrable
      integral_norm_summable := Summable.of_finite }

end

end Boltzmann.HardSphere
