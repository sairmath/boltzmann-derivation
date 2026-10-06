module

public import Boltzmann.HardSphere.Proposition512Equation533Parameters
public import Boltzmann.HardSphere.Proposition512Equation533ActualErrorOrbit
public import Boltzmann.HardSphere.Remark513Equation532PhysicalChartedDefinition511

/-!
# Conditional assembly of equation (5.33)

This file isolates the final, conditional assembly step in the proof of
Proposition 5.12.  The analytic content of the grand-canonical expansion,
label-subset reindexing, complementary integration, epsilon cancellation,
and equation-(5.17) error extraction is supplied as an explicit integrated
equation-(5.39) boundary.  That boundary is stated on the two dependent
Remark-5.13 orbit carriers which remain after normalization.

The regular orbit uses the physical equation-(5.32) signed term with the
carrier-exact Penrose operator conjugated into the normalized physical line
chart.  Carrier-exact equation (5.15), finite-coordinate density symmetry,
signed integrability, and regular-orbit summability then turn it into the
direct Definition-5.11 regular class sum through equation (5.34), without a
raw-index chart-compatibility premise.  The error is always the supplied
integrated equation-(5.17) `O1` orbit.  It is never replaced by the signed
Penrose error-class term.  Its explicit domination by the unsigned
equation-(5.32) orbit gives the direct Definition-5.11 upper error-class
bound.

All missing structural and analytic inputs remain hypotheses.  In
particular, the theorem below does not construct the integrated boundary and
does not close Proposition 5.12.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## The explicit post-equation-(5.39) boundary -/

/-- The pointwise equality proposed after carrying the grand-canonical
identity through equation (5.39).

The first `tsum` is the regular physical-coordinate equation-(5.32) orbit.
The second is the genuinely supplied integrated equation-(5.17) error orbit.
Supplying this predicate is the still-missing analytic bridge; its definition
does not assert that the bridge has been proved.  The raw `tsum`s in this
predicate are not proof-carrying.  The assembly theorem below separately
requires the regular and upper orbit summability that also proves summability
of the dominated actual-error orbit. -/
def Definition512Equation539IntegratedBoundary
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (i : Fin parameters.L) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d (i.1 + 1) (parameters.definition57ParametersAt i) s)
    (z : PaperConfiguration d s) : Prop :=
  definition533TargetTruncatedCorrelation data decomposition analytic i s z =
    (∑' index : Definition511FRemark513OrbitIndex
        (parameters.definition57ParametersAt i) (i.1 + 1) s,
      definition511FEquation532PhysicalChartedOrbitTerm
        (parameters.definition57ParametersAt i) s penrose
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        regularIntegrableFamily z index) +
      ∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        actualOrbit z index

/-! ## Conditional equation (5.33) -/

/-- Assemble the two displayed statements in equation (5.33) from an
explicit integrated equation-(5.39) boundary.

The first conjunct rewrites the regular dependent orbit as the literal
Definition-5.11 regular class `tsum`.  Its residual is the supplied actual
equation-(5.17) error orbit.  The second conjunct bounds that same residual
by the direct unsigned Definition-5.11 error-class `tsum`.

Regular charted integrability, normalized physical equation-(5.15)
covariance on exact regular representatives, and finite-coordinate density
symmetry are required because only the regular signed term is descended.  No
physical signed error-family hypothesis appears: the residual is the actual
`O1` error, not a signed Penrose error-class surrogate. -/
theorem definition512Equation533_of_integratedBoundary
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (i : Fin parameters.L) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    (equation515 :
      Definition57ExactFNormalizedPhysicalEquation515
        (parameters.definition57ParametersAt i) s penrose)
    (densityInvariant :
      Definition57RealDensityFinEquivInvariant
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperRealizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (upperNaturality :
      Definition57ExactFErrorEquation532UpperNaturalityFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        upperRealizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        upperRealizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d (i.1 + 1) (parameters.definition57ParametersAt i) s)
    (actualDomination : Definition512Equation533ActualErrorOrbitDomination
      (parameters.definition57ParametersAt i) s upperRealizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      upperIntegrableFamily actualOrbit)
    (z : PaperConfiguration d s)
    (regularOrbitSummable : Summable
      (definition511FEquation532PhysicalChartedOrbitTerm
        (parameters.definition57ParametersAt i) s penrose
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        regularIntegrableFamily z))
    (upperOrbitSummable : Summable
      (definition511FErrorEquation532UpperOrbitTerm
        (parameters.definition57ParametersAt i) s upperRealizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        upperIntegrableFamily z))
    (integratedBoundary : Definition512Equation539IntegratedBoundary
      data decomposition analytic i s penrose regularIntegrableFamily
        actualOrbit z) :
    (definition533TargetTruncatedCorrelation
        data decomposition analytic i s z =
      (∑' moleculeClass : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition511FEquation532PhysicalChartedSignedTerm
          (parameters.definition57ParametersAt i) s equation515
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity
            data decomposition analytic i)
          densityInvariant regularIntegrableFamily moleculeClass z) +
        ∑' index : Definition511FErrorRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          actualOrbit z index) ∧
      |∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        actualOrbit z index| ≤
        ∑' moleculeClass : Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition511FErrorEquation532UpperTerm
            (parameters.definition57ParametersAt i) s upperRealizations
            upperNaturality
            (definition533PreviousTruncatedDensity
              data decomposition analytic i)
            (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
              (definition533PreviousTruncatedDensity
                data decomposition analytic i)
              densityInvariant)
            upperIntegrableFamily moleculeClass z := by
  have regularFlattening :=
    definition511FEquation532PhysicalChartedSignedTerm_equation534_orbitSum
      (parameters.definition57ParametersAt i) s equation515
      parameters.epsilon parameters.positiveLayerWidth
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      densityInvariant regularIntegrableFamily z regularOrbitSummable
  have actualOrbitSummable :
      Definition512Equation533ActualErrorOrbitSummable actualOrbit z :=
    Definition512Equation533ActualErrorOrbitSummable.of_upperOrbit
      (parameters.definition57ParametersAt i) s upperRealizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      upperIntegrableFamily actualOrbit actualDomination z
      upperOrbitSummable
  constructor
  · calc
      definition533TargetTruncatedCorrelation
          data decomposition analytic i s z =
          (∑' index : Definition511FRemark513OrbitIndex
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition511FEquation532PhysicalChartedOrbitTerm
              (parameters.definition57ParametersAt i) s penrose
              parameters.epsilon parameters.positiveLayerWidth
              (definition533PreviousTruncatedDensity
                data decomposition analytic i)
              regularIntegrableFamily z index) +
            ∑' index : Definition511FErrorRemark513OrbitIndex
                (parameters.definition57ParametersAt i) (i.1 + 1) s,
              actualOrbit z index := integratedBoundary
      _ = (∑' moleculeClass : Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition511FEquation532PhysicalChartedSignedTerm
              (parameters.definition57ParametersAt i) s equation515
              parameters.epsilon parameters.positiveLayerWidth
              (definition533PreviousTruncatedDensity
                data decomposition analytic i)
              densityInvariant regularIntegrableFamily moleculeClass z) +
            ∑' index : Definition511FErrorRemark513OrbitIndex
                (parameters.definition57ParametersAt i) (i.1 + 1) s,
              actualOrbit z index := by
        rw [regularFlattening]
  · change
      |definition512Equation533ActualErrorOrbitSum actualOrbit z
        actualOrbitSummable| ≤ _
    exact definition512Equation533ActualErrorOrbitSum_abs_le_upperClassTsum
      (parameters.definition57ParametersAt i) s upperRealizations
      upperNaturality
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
        (definition533PreviousTruncatedDensity
          data decomposition analytic i)
        densityInvariant)
      upperIntegrableFamily actualOrbit actualDomination z
      actualOrbitSummable upperOrbitSummable

end

end Boltzmann.HardSphere
