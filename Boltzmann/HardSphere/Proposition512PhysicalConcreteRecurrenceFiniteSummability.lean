module

public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrence
public import Boltzmann.HardSphere.Remark513Equation532Definition511FiniteSummability

/-!
# Proposition-5.12 recurrence boundary from finite error orbits

The exact Definition-5.11 error quotient is finite, and every dependent
Remark-5.13 nonroot-permutation fiber is finite.  Hence the complete unsigned
error orbit is summable at every paper root without a separate pointwise or
uniform summability premise.

This module supplies the minimal adapter to the existing uniform physical
recurrence boundary.  It retains the source assembly, equation-(5.15)
covariance, density covariance, regular and upper integrability, and upper
naturality inputs.  Only the former `forall z` upper-class summability input
is removed.  Positivity of `epsilon` is not used in this finite-index route.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition512PhysicalConcreteRecurrenceBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {unsignedBlocks :
    Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
      (s := s) data i}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}
  {actualAssembly :
    Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations}

/-- Construct the uniform Proposition-5.12 recurrence boundary with no
separate upper-class or upper-orbit summability premise.

The complete dependent error-orbit index is finite: its base is the finite
exact Definition-5.11 error quotient and each nonroot-permutation fiber has a
`Fintype` instance.  The remaining arguments are exactly the non-summability
arguments of `of_upperClassSummable`. -/
def of_finiteErrorClasses
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          penrose unsignedBlocks realizations actualAssembly z)
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      (parameters.definition57ParametersAt i) s penrose)
    (densityInvariant : Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data decomposition analytic i))
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperNaturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources penrose
        unsignedBlocks realizations actualAssembly where
  sourceAssembly := sourceAssembly
  equation515 := equation515
  densityInvariant := densityInvariant
  regularIntegrableFamily := regularIntegrableFamily
  upperNaturality := upperNaturality
  upperIntegrableFamily := upperIntegrableFamily
  upperOrbitSummable _z := by
    letI : Finite
        (Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s) :=
      definition511FError_finite
    exact Summable.of_finite

end Definition512PhysicalConcreteRecurrenceBoundary

end

end Boltzmann.HardSphere
