module

public import Boltzmann.HardSphere.Definition537RealizedRegularOrderPreservingInvariance
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootRealizedRegularClassFirstFinite

/-!
# The realized regular local orbit boundary from the 5.7(2c) invariance

The local orbit boundary of the paper-root regular class-first data carries the
subset aggregate covariance as one of its three fields.  That field now has a
constructor from a Definition-5.7(2c) invariance of the supported factorized
operator, so the local orbit boundary inherits one.

This is a change of shape and it raises the count of covariance-related
assumptions from one to two.  In place of the aggregate equality, which is a
family of equalities between series of integrals indexed by admissible tail
subsets, the caller supplies the factorized invariance together with the
support-transport hypothesis.  Both remain visible named assumptions and
neither is proved.

The strength of the substitution should be read carefully.  The invariance is
logically stronger than the aggregate equality it discharges: it quantifies
over all pairs of realized retained classes related by an order-preserving
relabeling, not only over those arising from an equation-(5.37) normalization,
and because the factorization boundaries at two retained classes are
independently chosen it also asserts that two independently chosen
discarded-block sums agree.  The representative witness and the realized-orbit
closure field are carried through verbatim.

The class-first constructor at the end of the module puts this together with
the termwise-integrability reduction of the integral-reindexing field.  Its
support and invariance inputs are indexed by the ambient tail count alone,
rather than by a Definition-5.11 class together with a tail count, because
neither depends on the class.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-- Construct the realized regular local orbit boundary with its aggregate
covariance field supplied by the Definition-5.7(2c) factorized invariance and
the support-transport hypothesis.

The representative witness and the realized placement orbit boundary are
unchanged inputs. -/
def Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary.of_orderPreservingInvariance
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    {penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n))}
    {factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n)}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (representative :
      Definition538PhysicalPaperRootRealizedRegularClassTailWitness sources
        definition511Class k)
    (support :
      Definition537PhysicalPaperRootRealizedRegularNormalizationSupport
        (sources
          (s + (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k)) (by omega)))
    (invariance :
      Definition537PhysicalPaperRootRealizedRegularFactorizedOrderPreservingInvariance
        (factorization
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k)))
    (fullOrbit :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        (sources
          (s + (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k)) (by omega)) representative.2) :
    Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary
      data i family sources z penroseBlock factorization definition511Class
      k where
  representative := representative
  aggregateCovariance :=
    Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary.of_orderPreservingInvariance
      support representative.1 invariance
  fullOrbit := fullOrbit

/-! ## The class-first boundary from the same inputs -/

/-- Construct the paper-root regular class-first boundary with both reductions
in place: the integral-reindexing field from termwise integrability, and the
local orbit field from the Definition-5.7(2c) factorized invariance together
with the support-transport hypothesis.

The support and invariance inputs are indexed by the ambient tail count alone,
since neither depends on the Definition-5.11 class.  The Penrose block, the
source factorization, the representative witnesses, the realized placement
orbit boundaries, and the shifted product-norm summability are unchanged
inputs. -/
def Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.of_termIntegrable_orderPreservingInvariance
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
    (shifted_product_norm_summable :
      Summable fun indexed :
          Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s × ℕ ↦
        ‖definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
          data i family sources z penroseBlock factorization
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
          indexed.1 indexed.2‖) :
    Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources z :=
  Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.of_termIntegrable
    penroseBlock factorization term_integrable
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
    shifted_product_norm_summable

end

end Boltzmann.HardSphere
