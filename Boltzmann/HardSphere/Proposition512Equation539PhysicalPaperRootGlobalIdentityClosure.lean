module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalActualErrorPaperRootConsumer
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootSourceSplit

/-!
# Paper-root global identity closure for equation (5.39)

The source split now reaches the support-aware regular class-first series and
the unchanged actual ambient source series.  This module isolates the two
remaining source-to-post-`L1` equalities and the two genuine orbit-summability
facts needed to construct the existing paper-root equation-(5.39) consumer.

The regular equality is stated on the honest zero-extended realized-support
family.  The actual equality keeps the source-derived paper-root actual orbit
unchanged.  Neither equality is inferred from broad placement coverage, and
the global equation-(5.39) identity is derived rather than retained as a
field of this boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Four residual global facts -/

/-- The exact global data still needed after the support-aware source split.

The first two fields certify genuine orbit sums.  The third is the regular
equation-(5.38)--(5.39) source-to-post-`L1` bridge on the zero-extended
realized-support family.  The fourth is the corresponding bridge from the
unchanged actual ambient source to the paper-root actual-error orbit. -/
structure Definition539PhysicalPaperRootGlobalIdentityClosureBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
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
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (z : PaperConfiguration d s)
    (regularBoundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z)) : Prop where
  /-- Genuine summability of the complete regular post-`L1` orbit. -/
  regularPostL1Orbit_summable : Summable
    (definition539RegularPostL1OrbitTerm data realBoundary i penrose z)
  /-- Genuine summability of the unsigned upper error orbit. -/
  upperOrbit_summable : Summable
    (definition511FErrorEquation532UpperOrbitTerm
      (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      upperIntegrableFamily z)
  /-- The support-aware regular class-first source, with the unique exterior
  root factor, equals the complete regular post-`L1` orbit. -/
  regularShifted_eq_regularPostL1Orbit :
    parameters.epsilon ^ (s * (d - 1)) *
        (∑' definition511Class : Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' k : ℕ,
            definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
              data i family sources (paperConfigurationToConfiguration z)
              regularBoundary.penroseBlock regularBoundary.factorization
              regularBoundary.localOrbit definition511Class k) =
      ∑' index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z index
  /-- The unchanged actual ambient source, with the same unique root factor,
  equals the source-derived paper-root actual-error orbit. -/
  actualAmbientSource_eq_actualOrbit :
    parameters.epsilon ^ (s * (d - 1)) *
        (∑' n : ℕ,
          definition539PhysicalPaperRootActualAmbientSourceSummand data i
            family sources (paperConfigurationToConfiguration z) n) =
      ∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition512Equation533PhysicalActualErrorPaperRootOrbit
          decomposition analytic compatibility realBoundary i family sources
            unsignedBlocks realizations assembly z index

namespace Definition539PhysicalPaperRootGlobalIdentityClosureBoundary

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
  {regularBoundary :
    Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z)}

/-- Construct the existing paper-root equation-(5.39) consumer.  Its global
identity follows from the derived source split and the two explicit branch
bridges; it is not an additional premise. -/
theorem toConsumer
    (boundary : Definition539PhysicalPaperRootGlobalIdentityClosureBoundary
      data decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly penrose upperIntegrableFamily z
          regularBoundary) :
    Definition512Equation539PhysicalActualErrorPaperRootConsumerBoundary
      data decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly penrose upperIntegrableFamily z where
  regularPostL1Orbit_summable := boundary.regularPostL1Orbit_summable
  upperOrbit_summable := boundary.upperOrbit_summable
  equation539 := by
    calc
      definition533TargetTruncatedCorrelation data decomposition analytic
          i s z =
        parameters.epsilon ^ (s * (d - 1)) *
          ((∑' definition511Class : Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            ∑' k : ℕ,
              definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
                data i family sources (paperConfigurationToConfiguration z)
                regularBoundary.penroseBlock regularBoundary.factorization
                regularBoundary.localOrbit definition511Class k) +
            ∑' n : ℕ,
              definition539PhysicalPaperRootActualAmbientSourceSummand data i
                family sources (paperConfigurationToConfiguration z) n) :=
        definition539PhysicalPaperRootTarget_eq_regularClassFirst_add_actualAmbient
          data decomposition analytic compatibility realBoundary i family
            sources z regularBoundary
      _ = parameters.epsilon ^ (s * (d - 1)) *
            (∑' definition511Class : Definition511F
                (parameters.definition57ParametersAt i) (i.1 + 1) s,
              ∑' k : ℕ,
                definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
                  data i family sources (paperConfigurationToConfiguration z)
                  regularBoundary.penroseBlock regularBoundary.factorization
                  regularBoundary.localOrbit definition511Class k) +
          parameters.epsilon ^ (s * (d - 1)) *
            (∑' n : ℕ,
              definition539PhysicalPaperRootActualAmbientSourceSummand data i
                family sources (paperConfigurationToConfiguration z) n) := by
        ring
      _ = (∑' index : Definition511FRemark513OrbitIndex
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition539RegularPostL1OrbitTerm data realBoundary i penrose z
              index) +
          ∑' index : Definition511FErrorRemark513OrbitIndex
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition512Equation533PhysicalActualErrorPaperRootOrbit
              decomposition analytic compatibility realBoundary i family
                sources unsignedBlocks realizations assembly z index := by
        rw [boundary.regularShifted_eq_regularPostL1Orbit,
          boundary.actualAmbientSource_eq_actualOrbit]

end Definition539PhysicalPaperRootGlobalIdentityClosureBoundary

end

end Boltzmann.HardSphere
