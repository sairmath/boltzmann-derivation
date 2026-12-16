module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPostL1TonelliAssembly
public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorOrbitSupport

/-!
# The physical actual-error orbit supplied by the Tonelli assembly

The support-injectivity-free post-`L1` assembly produces the concrete
equation-(5.17) actual output on every normalized no-link exact-error
representative.  This file places that output on the dependent Remark-5.13
orbit with its unique factor `1 / (|M|_p - s)!` and exposes the domination
and summability statements consumed by equation (5.33).

This construction does not identify the grand-canonical actual-error source
sum with the resulting orbit sum.  That equality still requires the complete
equation-(5.36)--(5.39) tail-placement reindexing and covariance argument.
No regular Penrose term is used here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## The source-derived post-L1 boundary -/

/-- The strict physical sector family selected by one Tonelli assembly. -/
abbrev definition512Equation533PhysicalActualErrorSectorFamily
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
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :=
  definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
    sources unsignedBlocks assembly.physicalErrorMajorants

/-- The exact post-`L1` actual-error boundary derived from the physical
equation-(5.25)/(5.26) source, strict quotient-fiber majorants, and the
multi-preimage Tonelli bridge. -/
theorem definition512Equation533PhysicalActualErrorPostL1Boundary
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
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition538Equation517ActualErrorPostL1Boundary data decomposition
      analytic i family
        (definition512Equation533PhysicalActualErrorSectorFamily assembly)
        realizations :=
  assembly.toActualErrorPostL1Boundary decomposition analytic compatibility
    realBoundary

/-! ## The concrete Remark-5.13 orbit -/

/-- The actual equation-(5.17) post-`L1` contribution on the complete
dependent Remark-5.13 error orbit.  The orbit constructor contributes exactly
one normalization factor `1 / (|M|_p - s)!`. -/
noncomputable def definition512Equation533PhysicalActualErrorOrbit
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
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition512Equation533IntegratedActualErrorOrbit
      d (i.1 + 1) (parameters.definition57ParametersAt i) s :=
  let postL1 := definition512Equation533PhysicalActualErrorPostL1Boundary
    decomposition analytic compatibility realBoundary i family sources
      unsignedBlocks realizations assembly
  definition512Equation533PostL1ActualErrorOrbit
    (parameters.definition57ParametersAt i) s realizations
    (definition538Equation517PostL1ActualOutput
      (definition512Equation533PhysicalActualErrorSectorFamily assembly))
    postL1.postL1ActualOutput_integrableFamily

/-- The physical actual-error orbit is bounded termwise by the direct upper
equation-(5.32) orbit on the same dependent index. -/
theorem definition512Equation533PhysicalActualErrorOrbit_domination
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
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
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
      (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
        compatibility realBoundary i family sources unsignedBlocks
          realizations assembly) := by
  let postL1 := definition512Equation533PhysicalActualErrorPostL1Boundary
    decomposition analytic compatibility realBoundary i family sources
      unsignedBlocks realizations assembly
  simpa only [definition512Equation533PhysicalActualErrorOrbit] using
    definition512Equation533PostL1ActualErrorOrbit_domination
      (parameters.definition57ParametersAt i) s realizations
      (definition538Equation517PostL1ActualOutput
        (definition512Equation533PhysicalActualErrorSectorFamily assembly))
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      postL1.postL1ActualOutput_domination
      postL1.postL1ActualOutput_integrableFamily upperIntegrableFamily
      parameters.epsilon_positive

/-- Summability of the direct upper orbit gives genuine summability of the
source-derived physical actual-error orbit. -/
theorem definition512Equation533PhysicalActualErrorOrbit_summable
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
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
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
      (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
        compatibility realBoundary i family sources unsignedBlocks
          realizations assembly) z := by
  let postL1 := definition512Equation533PhysicalActualErrorPostL1Boundary
    decomposition analytic compatibility realBoundary i family sources
      unsignedBlocks realizations assembly
  simpa only [definition512Equation533PhysicalActualErrorOrbit] using
    Definition512Equation533ActualErrorOrbitSummable.of_postL1Actual
      (parameters.definition57ParametersAt i) s realizations
      (definition538Equation517PostL1ActualOutput
        (definition512Equation533PhysicalActualErrorSectorFamily assembly))
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      postL1.postL1ActualOutput_domination
      postL1.postL1ActualOutput_integrableFamily upperIntegrableFamily
      parameters.epsilon_positive z upperOrbitSummable

/-- The complete source-derived actual-error orbit sum satisfies the printed
upper Definition-5.11 error-class bound.  This theorem is an estimate for the
constructed physical orbit; it does not assert that the orbit sum is already
equal to the error remainder in the current-layer correlation. -/
theorem definition512Equation533PhysicalActualErrorOrbit_tsum_abs_le_upperSum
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
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (densityInvariant : Definition57RealDensityMoleculeDataIsoInvariant
      (definition533PreviousTruncatedDensity
        data decomposition analytic i))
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
        upperIntegrableFamily z))
    (upperClassSummable : Definition511FErrorEquation532UpperSummable
      (parameters.definition57ParametersAt i) s realizations naturality
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      densityInvariant upperIntegrableFamily z) :
    |∑' index : Definition511FErrorRemark513OrbitIndex
        (parameters.definition57ParametersAt i) (i.1 + 1) s,
      definition512Equation533PhysicalActualErrorOrbit decomposition analytic
        compatibility realBoundary i family sources unsignedBlocks
          realizations assembly z index| ≤
      definition511FErrorEquation532UpperSum
        (parameters.definition57ParametersAt i) s realizations naturality
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        densityInvariant upperIntegrableFamily z upperClassSummable := by
  let actualOrbit := definition512Equation533PhysicalActualErrorOrbit
    decomposition analytic compatibility realBoundary i family sources
      unsignedBlocks realizations assembly
  have domination : Definition512Equation533ActualErrorOrbitDomination
      (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      upperIntegrableFamily actualOrbit :=
    definition512Equation533PhysicalActualErrorOrbit_domination
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly upperIntegrableFamily
  have actualSummable : Definition512Equation533ActualErrorOrbitSummable
      actualOrbit z :=
    definition512Equation533PhysicalActualErrorOrbit_summable
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly upperIntegrableFamily z
          upperOrbitSummable
  simpa only [actualOrbit, definition512Equation533ActualErrorOrbitSum] using
    definition512Equation533ActualErrorOrbitSum_abs_le_upperSum
      (parameters.definition57ParametersAt i) s realizations naturality
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      densityInvariant upperIntegrableFamily actualOrbit domination z
      actualSummable upperOrbitSummable upperClassSummable

/-- An unsupported Definition-5.11 error class contributes zero to the
physical actual-error orbit solely through the explicit support extension. -/
theorem definition512Equation533PhysicalActualErrorOrbit_eq_zero_of_unsupportedClass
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
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (index : Definition511FErrorRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (unsupported : ¬ Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s index.1)
    (z : PaperConfiguration d s) :
    definition512Equation533PhysicalActualErrorOrbit decomposition analytic
        compatibility realBoundary i family sources unsignedBlocks
          realizations assembly z index = 0 := by
  let postL1 := definition512Equation533PhysicalActualErrorPostL1Boundary
    decomposition analytic compatibility realBoundary i family sources
      unsignedBlocks realizations assembly
  simpa only [definition512Equation533PhysicalActualErrorOrbit] using
    definition512Equation533PostL1ActualErrorOrbit_eq_zero_of_unsupportedClass
      postL1 index unsupported z

end

end Boltzmann.HardSphere
