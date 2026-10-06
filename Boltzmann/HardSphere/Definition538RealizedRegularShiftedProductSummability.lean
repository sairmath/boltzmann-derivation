module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootRealizedRegularClassFirst
public import Boltzmann.HardSphere.Remark513Equation532Definition511RegularFinite

/-!
# Product summability of the regular shifted orbit term from rowwise summability

The last analytic field of the paper-root regular class-first boundary is
absolute summability of the zero-extended shifted orbit term over the product
of the Definition-5.11 regular quotient with the tail counts.  The quotient is
finite; the tail counts are not.  This module removes the product structure,
leaving the genuine analytic statement one class at a time.

That is all it does.  The rowwise summability in the tail count is a real
estimate and remains an input.

The corresponding step on the actual-error branch is the closing move of
`Proposition512Equation538PhysicalActualErrorAutomaticShiftedSummabilityClassFirst`,
where rowwise summability is in turn derived from source-tail-marginal bridges
and a nonroot integral-`tsum` boundary.  That derivation has no regular
counterpart at present, for two reasons recorded here so the search is not
repeated.  First, the regular branch has no standalone equation-(5.38)
source-tail-marginal bridge: the statement that a supported factorized
full-tail integral equals an unweighted nonroot integral at the chosen
normalized representative exists only as the field
`supportedPlacementFullTail_eq_nonrootPhysical` of the equation-(5.39) regular
support bridge, which itself contains the class-first boundary, so using it
here would be circular.  Second, the regular permutation carrier depends on the
tail count, since `permutationSum` sums over the nonroot-line permutations of
the anchor of the tail-dependent realized placement, whereas the actual
branch's carrier is the fixed chosen normalized representative of the class.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-- Absolute summability of the regular shifted orbit term over the product
carrier follows from absolute summability in the tail count at each
Definition-5.11 regular class, because that quotient is finite.

The rowwise input is a genuine analytic statement and is not proved here. -/
theorem definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm_productNormSummable_of_rowSummable
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (orbitFamily : ∀ definition511Class k,
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary
          data i family sources z penroseBlock factorization
          definition511Class k)
    (rowSummable : ∀ definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s,
      Summable fun k : ℕ ↦
        ‖definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
          data i family sources z penroseBlock factorization orbitFamily
          definition511Class k‖) :
    Summable fun indexed :
        Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s × ℕ ↦
      ‖definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
        data i family sources z penroseBlock factorization orbitFamily
        indexed.1 indexed.2‖ := by
  classical
  letI : Finite (Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :=
    definition511F_finite
  exact (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
    ⟨rowSummable, Summable.of_finite⟩

/-- The paper-root regular class-first boundary with its shifted product-norm
summability supplied by rowwise summability in the tail count.

Only the shape of that one field changes: the product carrier is replaced by a
per-class statement, because the Definition-5.11 regular quotient is finite.
Every other input, including the termwise integrability and the local orbit
family, is carried through verbatim. -/
def Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.of_rowSummable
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
    (integration : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n)
    (localOrbit : ∀ definition511Class k,
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary
          data i family sources z penroseBlock factorization
          definition511Class k)
    (rowSummable : ∀ definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s,
      Summable fun k : ℕ ↦
        ‖definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
          data i family sources z penroseBlock factorization localOrbit
          definition511Class k‖) :
    Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources z where
  penroseBlock := penroseBlock
  factorization := factorization
  integration := integration
  localOrbit := localOrbit
  shifted_product_norm_summable :=
    definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm_productNormSummable_of_rowSummable
      data i family sources z penroseBlock factorization localOrbit
      rowSummable

end

end Boltzmann.HardSphere
