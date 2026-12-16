module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootZeroExtendedPostL1Adapter
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalOrbitAssembly

/-!
# Paper-root zero-extended actual-error consumer

This module sends the preferred paper-root Tonelli assembly directly
to the existing integrated actual-error orbit and conditional equation-(5.33)
APIs.  It does not convert the support-only assembly back to the older broad
complement-enumeration boundary.

The zero-extended normalized-tail boundary has already discharged sector-tail
integrability and the non-root integral--series boundary before this layer is
entered.  Realized support, full flow, the Tonelli retained-lift bridge, and
the realization chart remain explicit upstream inputs.  The global
equation-(5.39) identity and regular/upper orbit summability remain explicit
here.  No realized support, full flow, equation (5.6), positivity, or orbit
coverage is constructed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Direct paper-root actual-error orbit -/

/-- The strict sector family carried by the preferred paper-root Tonelli
assembly. -/
private abbrev definition512Equation533PhysicalActualErrorPaperRootSectorFamily
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :=
  definition536Equation517PhysicalActualErrorPaperRootSectorFamily
    sources unsignedBlocks assembly.realizedSupport assembly.paperRootMajorants
      assembly.fullFlow

/-- The exact post-`L1` boundary derived from the preferred paper-root Tonelli
assembly.  No additional tail-integrability or non-root integral--series
argument appears. -/
private theorem definition512Equation533PhysicalActualErrorPaperRootPostL1Boundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition538Equation517ActualErrorPostL1Boundary data decomposition
      analytic i family
        (definition512Equation533PhysicalActualErrorPaperRootSectorFamily
          assembly)
        realizations :=
  assembly.toActualErrorPostL1Boundary decomposition analytic compatibility
    realBoundary

/-- The source-derived actual equation-(5.17) output on the dependent
Remark-5.13 orbit, now built from the paper-root Tonelli assembly. -/
noncomputable def definition512Equation533PhysicalActualErrorPaperRootOrbit
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition512Equation533IntegratedActualErrorOrbit
      d (i.1 + 1) (parameters.definition57ParametersAt i) s :=
  let postL1 :=
    definition512Equation533PhysicalActualErrorPaperRootPostL1Boundary
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly
  definition512Equation533PostL1ActualErrorOrbit
    (parameters.definition57ParametersAt i) s realizations
    (definition538Equation517PostL1ActualOutput
      (definition512Equation533PhysicalActualErrorPaperRootSectorFamily
        assembly))
    postL1.postL1ActualOutput_integrableFamily

/-- The paper-root physical actual-error orbit supplies the existing
upper-orbit domination predicate. -/
private theorem definition512Equation533PhysicalActualErrorPaperRootOrbit_domination
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity
          data decomposition analytic i)) :
    Definition512Equation533ActualErrorOrbitDomination
      (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      upperIntegrableFamily
      (definition512Equation533PhysicalActualErrorPaperRootOrbit
        decomposition analytic compatibility realBoundary i family sources
          unsignedBlocks realizations assembly) := by
  let postL1 :=
    definition512Equation533PhysicalActualErrorPaperRootPostL1Boundary
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly
  simpa only [definition512Equation533PhysicalActualErrorPaperRootOrbit] using
    definition512Equation533PostL1ActualErrorOrbit_domination
      (parameters.definition57ParametersAt i) s realizations
      (definition538Equation517PostL1ActualOutput
        (definition512Equation533PhysicalActualErrorPaperRootSectorFamily
          assembly))
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      postL1.postL1ActualOutput_domination
      postL1.postL1ActualOutput_integrableFamily upperIntegrableFamily
      parameters.epsilon_positive

/-- Upper-orbit summability gives genuine summability of the paper-root
physical actual-error orbit. -/
private theorem definition512Equation533PhysicalActualErrorPaperRootOrbit_summable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity
          data decomposition analytic i))
    (z : PaperConfiguration d s)
    (upperOrbitSummable : Summable
      (definition511FErrorEquation532UpperOrbitTerm
        (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        upperIntegrableFamily z)) :
    Definition512Equation533ActualErrorOrbitSummable
      (definition512Equation533PhysicalActualErrorPaperRootOrbit
        decomposition analytic compatibility realBoundary i family sources
          unsignedBlocks realizations assembly) z := by
  exact Definition512Equation533ActualErrorOrbitSummable.of_upperOrbit
    (parameters.definition57ParametersAt i) s realizations
    (definition533PreviousTruncatedDensity data decomposition analytic i)
    upperIntegrableFamily
    (definition512Equation533PhysicalActualErrorPaperRootOrbit
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly)
    (definition512Equation533PhysicalActualErrorPaperRootOrbit_domination
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly upperIntegrableFamily)
    z upperOrbitSummable

/-! ## Minimal equation-(5.39) consumer boundary -/

/-- The three remaining global fields needed after the preferred paper-root
Tonelli assembly has produced the actual-error orbit.

The first and second fields certify genuine regular and upper orbit sums.  The
third is the still-explicit global equation-(5.39) identity.  Actual-orbit
domination and summability are derived, not stored. -/
structure Definition512Equation539PhysicalActualErrorPaperRootConsumerBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity
          data decomposition analytic i))
    (z : PaperConfiguration d s) : Prop where
  /-- Genuine summability of the complete regular post-`L1` orbit. -/
  regularPostL1Orbit_summable : Summable
    (definition539RegularPostL1OrbitTerm data realBoundary i penrose z)
  /-- Genuine summability of the unsigned upper error orbit. -/
  upperOrbit_summable : Summable
    (definition511FErrorEquation532UpperOrbitTerm
      (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      upperIntegrableFamily z)
  /-- The remaining global equation-(5.39) identity on the paper-root
  actual-error orbit. -/
  equation539 :
    definition533TargetTruncatedCorrelation data decomposition analytic i s z =
      (∑' index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          index) +
        ∑' index : Definition511FErrorRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition512Equation533PhysicalActualErrorPaperRootOrbit
            decomposition analytic compatibility realBoundary i family
              sources unsignedBlocks realizations assembly z index

namespace Definition512Equation539PhysicalActualErrorPaperRootConsumerBoundary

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
  {unsignedBlocks :
    Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
      (s := s) data i}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}
  {assembly :
    Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {upperIntegrableFamily :
    Definition57ExactFErrorEquation532UpperIntegrableFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)}
  {z : PaperConfiguration d s}

/-- The consumer boundary derives the existing actual-error domination
predicate directly from the paper-root assembly. -/
private theorem actualOrbit_domination
    (_boundary :
      Definition512Equation539PhysicalActualErrorPaperRootConsumerBoundary
        data decomposition analytic compatibility realBoundary i family
          sources unsignedBlocks realizations assembly penrose
            upperIntegrableFamily z) :
    Definition512Equation533ActualErrorOrbitDomination
      (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      upperIntegrableFamily
      (definition512Equation533PhysicalActualErrorPaperRootOrbit
        decomposition analytic compatibility realBoundary i family sources
          unsignedBlocks realizations assembly) :=
  definition512Equation533PhysicalActualErrorPaperRootOrbit_domination
    decomposition analytic compatibility realBoundary i family sources
      unsignedBlocks realizations assembly upperIntegrableFamily

/-- The upper summability field derives genuine summability of the actual
paper-root orbit. -/
private theorem actualOrbit_summable
    (boundary :
      Definition512Equation539PhysicalActualErrorPaperRootConsumerBoundary
        data decomposition analytic compatibility realBoundary i family
          sources unsignedBlocks realizations assembly penrose
            upperIntegrableFamily z) :
    Definition512Equation533ActualErrorOrbitSummable
      (definition512Equation533PhysicalActualErrorPaperRootOrbit
        decomposition analytic compatibility realBoundary i family sources
          unsignedBlocks realizations assembly) z :=
  definition512Equation533PhysicalActualErrorPaperRootOrbit_summable
    decomposition analytic compatibility realBoundary i family sources
      unsignedBlocks realizations assembly upperIntegrableFamily z
        boundary.upperOrbit_summable

/-- Construct the existing physical equation-(5.39) orbit boundary. -/
theorem toPhysicalOrbitBoundary
    (boundary :
      Definition512Equation539PhysicalActualErrorPaperRootConsumerBoundary
        data decomposition analytic compatibility realBoundary i family
          sources unsignedBlocks realizations assembly penrose
            upperIntegrableFamily z) :
    Definition512Equation539PhysicalOrbitAssemblyBoundary data decomposition
      analytic compatibility realBoundary i s penrose
        (definition512Equation533PhysicalActualErrorPaperRootOrbit
          decomposition analytic compatibility realBoundary i family sources
            unsignedBlocks realizations assembly) z where
  regularPostL1Orbit_summable := boundary.regularPostL1Orbit_summable
  actualOrbit_summable := boundary.actualOrbit_summable
  equation539 := boundary.equation539

/-- Construct the exact integrated boundary consumed by the conditional
equation-(5.33) theorem. -/
theorem toIntegratedBoundary
    (boundary :
      Definition512Equation539PhysicalActualErrorPaperRootConsumerBoundary
        data decomposition analytic compatibility realBoundary i family
          sources unsignedBlocks realizations assembly penrose
            upperIntegrableFamily z)
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512Equation539IntegratedBoundary data decomposition analytic
      i s penrose regularIntegrableFamily
        (definition512Equation533PhysicalActualErrorPaperRootOrbit
          decomposition analytic compatibility realBoundary i family sources
            unsignedBlocks realizations assembly) z :=
  boundary.toPhysicalOrbitBoundary.toIntegratedBoundary
    regularIntegrableFamily

/-- Enter the existing conditional equation-(5.33) theorem directly.  The
actual domination and integrated equation-(5.39) boundary are both derived
from this three-field consumer boundary. -/
theorem toConditionalEquation533
    (boundary :
      Definition512Equation539PhysicalActualErrorPaperRootConsumerBoundary
        data decomposition analytic compatibility realBoundary i family
          sources unsignedBlocks realizations assembly penrose
            upperIntegrableFamily z)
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
    (upperNaturality :
      Definition57ExactFErrorEquation532UpperNaturalityFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations) :
    (definition533TargetTruncatedCorrelation
        data decomposition analytic i s z =
      (∑' moleculeClass : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition511FEquation532PhysicalChartedSignedTerm
          (parameters.definition57ParametersAt i) s equation515
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          densityInvariant regularIntegrableFamily moleculeClass z) +
        ∑' index : Definition511FErrorRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition512Equation533PhysicalActualErrorPaperRootOrbit
            decomposition analytic compatibility realBoundary i family
              sources unsignedBlocks realizations assembly z index) ∧
      |∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition512Equation533PhysicalActualErrorPaperRootOrbit
          decomposition analytic compatibility realBoundary i family sources
            unsignedBlocks realizations assembly z index| ≤
        ∑' moleculeClass : Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition511FErrorEquation532UpperTerm
            (parameters.definition57ParametersAt i) s realizations
            upperNaturality
            (definition533PreviousTruncatedDensity data decomposition analytic i)
            (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
              (definition533PreviousTruncatedDensity
                data decomposition analytic i)
              densityInvariant)
            upperIntegrableFamily moleculeClass z := by
  let physicalBoundary := boundary.toPhysicalOrbitBoundary
  have regularOrbitSummable :=
    physicalBoundary.regularPhysicalOrbit_summable regularIntegrableFamily
  exact definition512Equation533_of_integratedBoundary
    data decomposition analytic i s equation515 densityInvariant
    regularIntegrableFamily realizations upperNaturality upperIntegrableFamily
    (definition512Equation533PhysicalActualErrorPaperRootOrbit
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly)
    boundary.actualOrbit_domination z regularOrbitSummable
    boundary.upperOrbit_summable
    (boundary.toIntegratedBoundary regularIntegrableFamily)

end Definition512Equation539PhysicalActualErrorPaperRootConsumerBoundary

end

end Boltzmann.HardSphere
