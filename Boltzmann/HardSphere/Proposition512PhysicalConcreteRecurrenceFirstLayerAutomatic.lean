module

public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceFiniteSummability
public import Boltzmann.HardSphere.Proposition512Equation48PositiveSignedCompatibilityProvenance
public import Boltzmann.HardSphere.Proposition512Equation533DensityCovariance

/-!
# Automatic inputs of the Proposition-5.12 recurrence at paper layer `1`

Two inputs of the uniform physical recurrence are already theorems of the
Definition-4.8 dynamics data, but the recurrence endpoint and its boundary
constructors never used them.  This module wires both.

The positive/signed fiber-sum compatibility is generated unconditionally by
the dynamics data, so the endpoint below carries no compatibility premise.
At paper layer `1` the preceding equation-(5.32) density is the zero-layer
ordered product, that is the equation-(1.7) initial density, whose
finite-coordinate invariance is a theorem; so the first-layer boundary
constructor below carries no density-covariance premise either.

Nothing else moves.  The source assembly, equation-(5.15) covariance, and
the regular and upper integrability and naturality inputs are retained
verbatim, and the source assembly is still the field that transitively
contains the open covariance, regular-tail, and actual-branch data.
Proposition 5.12 is not made unconditional here.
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

/-- Construct the uniform Proposition-5.12 recurrence boundary at paper
layer `1` with neither an upper-orbit summability premise nor a
density-covariance premise.

Both removals are theorems, not weakenings: the dependent error-orbit index
is finite, and at `i.1 = 0` the preceding equation-(5.32) density is the
equation-(1.7) initial density, which commutes with every finite coordinate
equivalence.  The remaining arguments are exactly those of
`of_finiteErrorClasses` with `densityInvariant` deleted. -/
def of_finiteErrorClasses_firstLayer
    (firstLayer : i.1 = 0)
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          penrose unsignedBlocks realizations actualAssembly z)
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      (parameters.definition57ParametersAt i) s penrose)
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
        unsignedBlocks realizations actualAssembly :=
  of_finiteErrorClasses sourceAssembly equation515
    (definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
      data decomposition analytic i firstLayer)
    regularIntegrableFamily upperNaturality upperIntegrableFamily

end Definition512PhysicalConcreteRecurrenceBoundary

/-! ## The recurrence endpoint without a compatibility premise -/

/-- Proposition 5.12 with the positive/signed compatibility supplied by the
Definition-4.8 dynamics data instead of assumed.

The displayed recurrence and the displayed upper bound are unchanged; only
the compatibility input is now generated.  Every other premise, including
the recurrence boundary itself and hence its source assembly, is retained. -/
theorem proposition512_physicalRecurrence_of_data
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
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
    (dimensionAtLeastTwo : 2 ≤ d)
    (rootNumberPositive : 1 ≤ s)
    (boundary : Definition512PhysicalConcreteRecurrenceBoundary data
      decomposition analytic
        (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)
        realBoundary i family sources penrose unsignedBlocks realizations
        actualAssembly) :
    ∀ z : PaperConfiguration d s,
      (definition533TargetTruncatedCorrelation
          data decomposition analytic i s z =
        (∑' moleculeClass : Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition511FEquation532PhysicalChartedSignedTerm
            (parameters.definition57ParametersAt i) s boundary.equation515
            parameters.epsilon parameters.positiveLayerWidth
            (definition533PreviousTruncatedDensity
              data decomposition analytic i)
            boundary.densityInvariant boundary.regularIntegrableFamily
            moleculeClass z) +
          definition512PhysicalActualError decomposition analytic
            (definition48GrandCanonicalPositiveSignedCompatibility_of_data
              data)
            realBoundary i family sources unsignedBlocks realizations
              actualAssembly z) ∧
        |definition512PhysicalActualError decomposition analytic
            (definition48GrandCanonicalPositiveSignedCompatibility_of_data
              data)
            realBoundary i family sources unsignedBlocks realizations
              actualAssembly z| ≤
          ∑' moleculeClass : Definition511FError
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition511FErrorEquation532UpperTerm
              (parameters.definition57ParametersAt i) s realizations
              boundary.upperNaturality
              (definition533PreviousTruncatedDensity
                data decomposition analytic i)
              (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
                (definition533PreviousTruncatedDensity
                  data decomposition analytic i)
                boundary.densityInvariant)
              boundary.upperIntegrableFamily
              moleculeClass z :=
  proposition512_physicalRecurrence dimensionAtLeastTwo rootNumberPositive
    boundary

end

end Boltzmann.HardSphere
