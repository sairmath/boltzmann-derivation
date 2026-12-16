module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalEquation536IntegralReindexing
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRegularPairTailFinite
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootActualErrorFiniteClassFirst

/-!
# The fixed-tail `L1` boundary from termwise integrability alone

The explicit equation-(5.36) integral-reindexing boundary at one ambient tail
number has six fields: for each of the regular and the retained actual-error
branch, countability of the carrier, termwise Bochner integrability, and
summability of the integrated norms.

Four of the six are theorems.  Both carriers are finite -- the broad regular
pair-tail index and the retained actual-error tail index each have a proved,
premise-free finiteness result -- so both countability fields and both
integrated-norm summability fields follow.  Only the two termwise
integrability fields are genuine analytic inputs.

This is a removal of four hypotheses, not a change of shape.  The two
integrability fields are carried through verbatim.

The structure's own docstring gave the reason the countability witnesses were
explicit, namely that the strict physical quotient carriers have no global
`Countable` instances.  That reason no longer applies at these two carriers,
since the finiteness results were proved after it was written.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-- Construct the fixed-tail equation-(5.36) integral-reindexing boundary from
termwise integrability of the two source branches.

Countability of both carriers and summability of both integrated-norm families
are proved from finiteness of the carriers. -/
theorem Definition537PhysicalEquation536IntegralReindexingBoundary.of_termIntegrable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    (regular_term_integrable : ∀ indexed,
      Integrable
        (definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed) volume)
    (actualError_term_integrable : ∀ indexed,
      Integrable
        (definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed) volume) :
    Definition537PhysicalEquation536IntegralReindexingBoundary data i family
      sources z n := by
  letI : Finite (Definition537PhysicalRegularPairTailFiberIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i)) :=
    definition537PhysicalRegularPairTailFiberIndex_finite n (i.1 + 1) s
      (parameters.definition57ParametersAt i)
  letI : Finite (Definition537PhysicalActualErrorRetainedTailIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i)) :=
    definition537PhysicalActualErrorRetainedTailIndex_finite n (i.1 + 1) s
      (parameters.definition57ParametersAt i)
  exact
    { regular_index_countable := Finite.to_countable
      regular_term_integrable := regular_term_integrable
      regular_integral_norm_summable := Summable.of_finite
      actualError_index_countable := Finite.to_countable
      actualError_term_integrable := actualError_term_integrable
      actualError_integral_norm_summable := Summable.of_finite }

end

end Boltzmann.HardSphere
