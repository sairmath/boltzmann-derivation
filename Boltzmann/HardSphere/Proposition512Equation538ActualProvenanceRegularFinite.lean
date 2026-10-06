module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalIntegratedNormalizedTailReindexingActualProvenance
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRegularPairTailFinite

/-!
# The actual-provenance reindexing boundary with two fewer regular premises

The actual-provenance route to the integrated normalized-tail reindexing
boundary asks for five regular inputs at every ambient tail number:
countability of the broad regular pair-tail index, termwise Bochner
integrability, summability of the integrated norms, the integrated subset
covariance, and summability of the ambient product norms.

The broad regular pair-tail index is finite at every tail number, by
`definition537PhysicalRegularPairTailFiberIndex_finite`, which is proved with
no premises.  The countability premise and the integrated-norm summability
premise therefore both follow.

This is a removal of two hypotheses, not a change of shape.  The three
remaining regular inputs are carried through verbatim, as is the actual-error
class-first boundary, and the conclusion is the same boundary at the same
arguments.

Note which regular input is *not* removed.  The product-norm summability runs
over the pair of an ambient tail number and a Definition-5.11 regular class, so
it is a series over all tail numbers and is not a consequence of any finiteness
result here; likewise the covariance family is a genuine per-tail-number
hypothesis.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-- The actual-provenance reindexing boundary, with the regular countability
and integrated-norm summability premises discharged from finiteness of the
broad regular pair-tail index. -/
theorem
    Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRootActual_regularFinite
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    (actualClassFirst :
      Definition538PhysicalPaperRootActualErrorClassFirstBoundary
        data i family sources z)
    (regular_term_integrable : ∀ n indexed,
      Integrable
        (definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed) volume)
    (regularCovariance : ∀ n,
      Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary
        data i family sources z n)
    (regular_product_norm_summable : Summable fun indexed :
        ℕ × Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ‖definition537PhysicalRegularNormalizedIntegratedClassTerm
        data i family sources z indexed.1 indexed.2‖) :
    Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z := by
  letI (n : ℕ) : Finite (Definition537PhysicalRegularPairTailFiberIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i)) :=
    definition537PhysicalRegularPairTailFiberIndex_finite n (i.1 + 1) s
      (parameters.definition57ParametersAt i)
  exact
    Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRootActual
      actualClassFirst (fun _ ↦ Finite.to_countable) regular_term_integrable
      (fun _ ↦ Summable.of_finite) regularCovariance
      regular_product_norm_summable

end

end Boltzmann.HardSphere
