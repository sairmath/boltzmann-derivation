module

public import Boltzmann.HardSphere.Proposition512Equation533PhysicalConcreteSource
public import Boltzmann.HardSphere.Remark513Equation532Definition511FiniteSummability

/-!
# Pointwise equation-(5.33) boundary from finite error classes

The exact Definition-5.11 error quotient is finite, and every dependent
nonroot-permutation fiber is finite.  Hence the complete unsigned error orbit
at one fixed paper root is summable directly by `Summable.of_finite`.

The constructor below retains the equation-(5.15), density-covariance,
regular-integrability, upper-naturality, and upper-integrability fields of the
existing concrete-source boundary.  It fills only the formerly explicit
upper-orbit summability field and adds no positivity or uniform-in-root
premise.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition512Equation533PhysicalConcreteSourceBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {i : Fin parameters.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}
  {z : PaperConfiguration d s}

/-- Construct the pointwise concrete-source equation-(5.33) boundary without
a separate upper-orbit summability premise.  Every other field is retained
verbatim. -/
theorem of_finiteErrorClasses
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
    Definition512Equation533PhysicalConcreteSourceBoundary data decomposition
      analytic i penrose realizations z where
  equation515 := equation515
  densityInvariant := densityInvariant
  regularIntegrableFamily := regularIntegrableFamily
  upperNaturality := upperNaturality
  upperIntegrableFamily := upperIntegrableFamily
  upperOrbitSummable := by
    letI : Finite
        (Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s) :=
      definition511FError_finite
    exact Summable.of_finite

end Definition512Equation533PhysicalConcreteSourceBoundary

end

end Boltzmann.HardSphere
