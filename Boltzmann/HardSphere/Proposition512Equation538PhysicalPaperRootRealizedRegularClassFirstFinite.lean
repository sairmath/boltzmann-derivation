module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPaperRootRealizedRegularTailFinite
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootRealizedRegularClassFirst

/-!
# The regular class-first boundary from termwise integrability

The realized regular fixed-tail index is finite, so the integral-reindexing
field of the paper-root regular class-first boundary needs only termwise
integrability: countability of its carrier and summability of its integrated
norms are theorems.

This module exposes that at the class-first level, so a user of the
equation-(5.33) endpoint supplies integrability of each realized regular
source tail term rather than a packaged reindexing boundary at every ambient
tail count.

Two hypotheses are removed, and nothing else moves.  The Penrose block, the
source factorization, the local orbit on realized support, and the shifted
product-norm summability are carried through verbatim, and none of them is
touched by finiteness: the shifted carrier is indexed by a Definition-5.11
class together with a tail count ranging over all of the natural numbers, so
its summability is a genuine analytic statement and remains an input.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-- Construct the paper-root regular class-first boundary with the
integral-reindexing input reduced to termwise integrability.

The two removed conditions, countability of the realized fixed-tail carrier
and summability of its integrated norms, are proved from finiteness of that
carrier.  Every other field is unchanged. -/
def Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.of_termIntegrable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (term_integrable : ∀ n indexed,
      Integrable
        (definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
          data i family sources z n indexed) volume)
    (localOrbit : ∀ definition511Class k,
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary
          data i family sources z penroseBlock factorization
          definition511Class k)
    (shifted_product_norm_summable :
      Summable fun indexed :
          Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s × ℕ ↦
        ‖definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
          data i family sources z penroseBlock factorization localOrbit
          indexed.1 indexed.2‖) :
    Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources z where
  penroseBlock := penroseBlock
  factorization := factorization
  integration := fun n ↦
    Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary.of_termIntegrable
      (term_integrable n)
  localOrbit := localOrbit
  shifted_product_norm_summable := shifted_product_norm_summable

end

end Boltzmann.HardSphere
