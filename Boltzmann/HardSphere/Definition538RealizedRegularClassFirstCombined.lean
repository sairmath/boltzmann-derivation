module

public import Boltzmann.HardSphere.Definition538RealizedRegularLocalOrbitInvariance
public import Boltzmann.HardSphere.Definition538RealizedRegularShiftedProductSummability

/-!
# The regular class-first boundary from all three reductions at once

Three fields of the paper-root regular class-first boundary have been reduced
separately: the integral reindexing to termwise integrability, the local orbit
to a Definition-5.7(2c) invariance with a support-transport hypothesis, and the
shifted product-norm summability to a rowwise statement in the tail count.
This module supplies the boundary from all three at once, which is the form a
consumer of the equation-(5.33) endpoint actually wants.

Nothing new is proved.  The three reductions keep the character they had
individually: the reindexing one genuinely removes two hypotheses, since
finiteness of the realized fixed-tail carrier proves them; the local orbit one
changes shape and substitutes a logically stronger invariance together with the
support-transport hypothesis; and the summability one changes shape only,
because the Definition-5.11 regular quotient is finite while the tail counts are
not.

Proposition 5.12 is not made unconditional.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-- The paper-root regular class-first boundary from termwise integrability,
the Definition-5.7(2c) factorized invariance with its support transport, and
rowwise summability in the tail count.

The rowwise input is stated at the local orbit family this constructor builds,
so it refers to the same terms the boundary's own field would. -/
def Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.of_termIntegrable_orderPreservingInvariance_rowSummable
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
    (representative : ∀ definition511Class k,
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        Definition538PhysicalPaperRootRealizedRegularClassTailWitness sources
          definition511Class k)
    (support : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularNormalizationSupport
        (sources (s + n) (by omega)))
    (invariance : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularFactorizedOrderPreservingInvariance
        (factorization n))
    (fullOrbit : ∀ definition511Class k
        (supported :
          Definition538PhysicalPaperRootRealizedRegularClassTailSupport
            sources definition511Class k),
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        (sources
          (s + (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k)) (by omega))
        (representative definition511Class k supported).2)
    (rowSummable : ∀ definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s,
      Summable fun k : ℕ ↦
        ‖definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
          data i family sources z penroseBlock factorization
          (fun localClass localK localSupported ↦
            Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary.of_orderPreservingInvariance
              (representative localClass localK localSupported)
              (support
                (definition538PhysicalPaperRootRegularNonrootCount
                  localClass + localK))
              (invariance
                (definition538PhysicalPaperRootRegularNonrootCount
                  localClass + localK))
              (fullOrbit localClass localK localSupported))
          definition511Class k‖) :
    Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources z :=
  Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.of_rowSummable
    penroseBlock factorization
    (fun n ↦
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary.of_termIntegrable
        (term_integrable n))
    (fun definition511Class k supported ↦
      Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary.of_orderPreservingInvariance
        (representative definition511Class k supported)
        (support
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k))
        (invariance
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k))
        (fullOrbit definition511Class k supported))
    rowSummable

end

end Boltzmann.HardSphere
