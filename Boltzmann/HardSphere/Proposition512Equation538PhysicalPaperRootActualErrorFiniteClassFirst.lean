module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootActualErrorClassFirst
public import Boltzmann.HardSphere.Remark513Equation532Definition511FiniteSummability

/-!
# Finite fixed-tail provenance for the actual class-first boundary

The retained actual-error carrier at one ambient tail count is the literal
dependent sum of a Definition-5.11 error class, an admissible physical subset,
and an honest placement fiber.  The error-class quotient is finite, the
subset carrier is finite, and every placement fiber is either empty or a
surjective image of a finite nonroot-permutation carrier.  Hence this complete
fixed-tail carrier is finite without a support or coverage premise.

Consequently, the paper-root actual class-first integration boundary does not
need separate countability or integral-norm summability inputs.  Termwise
integrability suffices for those fixed-tail fields.  The support-conditional
covariance and the genuinely infinite class-by-tail product-norm summability
remain explicit and unchanged.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

/-- The residual placement fiber of one admissible exact-error tail subset is
finite: it is either empty or the surjective image of the finite nonroot-line
permutation family of any of its anchors.  This is the exact-error twin of
`definition537PhysicalRegularTailPlacementFiber_finite`. -/
theorem definition537PhysicalErrorTailPlacementFiber_finite
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      n definition511Class) :
    Finite (Definition537PhysicalErrorTailPlacementFiber subset) := by
  cases isEmpty_or_nonempty
      (Definition537PhysicalErrorTailPlacementFiber subset) with
  | inl empty =>
      letI := empty
      infer_instance
  | inr nonempty =>
      let fiber : Definition537PhysicalErrorTailPlacementFiber subset :=
        Classical.choice nonempty
      let anchor :=
        Definition537PhysicalErrorTailPlacementAnchor.ofFiber fiber
      exact Finite.of_surjective anchor.permutationToFiber
        anchor.permutationToFiber_surjective

/-- The complete retained actual-error fixed-tail carrier is finite. -/
theorem definition537PhysicalActualErrorRetainedTailIndex_finite
    (n ell s : ℕ) (parameters : Definition57Parameters) :
    Finite (Definition537PhysicalActualErrorRetainedTailIndex
      n ell s parameters) := by
  letI : Finite (Definition511FError parameters ell s) :=
    @definition511FError_finite parameters ell s
  letI (definition511Class : Definition511FError parameters ell s) :
      Finite (Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class) :=
    inferInstance
  letI (definition511Class : Definition511FError parameters ell s)
      (subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class) :
      Finite (Definition537PhysicalErrorTailPlacementFiber subset) :=
    definition537PhysicalErrorTailPlacementFiber_finite subset
  infer_instance

namespace Definition538PhysicalPaperRootActualErrorClassFirstBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s}

/-- Construct the actual paper-root class-first boundary from termwise
integrability, support-conditional covariance, and the genuine infinite-tail
product summability.  Fixed-tail countability and integral-norm summability
follow from finiteness of the literal retained carrier. -/
theorem of_termIntegrable
    (termIntegrable : ∀ n indexed,
      Integrable
        (definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed) volume)
    (covariance : ∀ n,
      Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
        data i family sources z n)
    (shiftedProductNormSummable : Summable fun indexed :
        Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s × ℕ ↦
      ‖definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
        data i family sources z indexed.1 indexed.2‖) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources z where
  integration n := by
    letI : Finite (Definition537PhysicalActualErrorRetainedTailIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i)) :=
      definition537PhysicalActualErrorRetainedTailIndex_finite
        n (i.1 + 1) s (parameters.definition57ParametersAt i)
    exact
      { index_countable := inferInstance
        term_integrable := termIntegrable n
        integral_norm_summable := Summable.of_finite }
  covariance := covariance
  shifted_product_norm_summable := shiftedProductNormSummable

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere
