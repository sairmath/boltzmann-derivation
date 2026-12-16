module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalGlobalActualErrorSourceOrbitBridge
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalGlobalRegularSourceOrbitBridge
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalOrbitAssembly

/-!
# Concrete physical source construction of the equation-(5.39) boundary

The integrated equation-(5.38) source is the sum of its regular and actual
equation-(5.17) error class-first branches, multiplied by the unique exterior
factor `epsilon^(s(d-1))`.  The two global source-orbit bridges identify those
branches separately with the regular post-`L1` orbit and the source-derived
physical actual-error orbit.

This file combines the two exact equalities and constructs the previously
abstract `Definition512Equation539PhysicalOrbitAssemblyBoundary`.  The
actual-error orbit is kept unchanged; it is not replaced by the signed
exact-error Penrose auxiliary or by the unsigned upper orbit.  Its separate
upper domination remains available through the existing equation-(5.33)
assembly.

The construction is conditional on the explicit placement covariance,
coordinate transport, Fubini, faithfulness, and summability data contained in
the two global bridges.  It adds no further analytic or geometric premise.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Concrete regular-plus-actual source boundary -/

/-- The normalized physical source data sufficient to construct the complete
regular-plus-actual post-`L1` equation-(5.39) boundary. -/
structure Definition539PhysicalConcreteSourceOrbitAssemblyBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (actualAssembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s) : Type where
  /-- The common concrete equation-(5.37)--(5.38) source normalization and
  class-first reindexing. -/
  reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
    data i family sources (paperConfigurationToConfiguration z)
  /-- Complete concrete regular source provenance. -/
  regular : Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary
    data realBoundary i family sources z penrose
  /-- Complete concrete actual equation-(5.17) error source provenance. -/
  actual : Definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary
    data decomposition analytic compatibility realBoundary i family sources
      unsignedBlocks realizations actualAssembly z

namespace Definition539PhysicalConcreteSourceOrbitAssemblyBoundary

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
  {z : PaperConfiguration d s}

/-! ## Constructing the former global equation-(5.39) boundary -/

/-- The concrete normalized source bridges construct the complete physical
equation-(5.39) orbit boundary.

The equality follows directly from the class-first equation-(5.38) source,
distribution of the single root epsilon factor over its two branches, and
the independently proved regular and actual global source-orbit endpoints. -/
theorem toPhysicalOrbitAssemblyBoundary
    (boundary : Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
      decomposition analytic compatibility realBoundary i family sources
        penrose unsignedBlocks realizations actualAssembly z) :
    Definition512Equation539PhysicalOrbitAssemblyBoundary data decomposition
      analytic compatibility realBoundary i s penrose
        (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
          compatibility realBoundary i family sources unsignedBlocks
            realizations actualAssembly) z where
  regularPostL1Orbit_summable := boundary.regular.orbit_summable
  actualOrbit_summable := boundary.actual.orbit_summable
  equation539 := by
    calc
      definition533TargetTruncatedCorrelation data decomposition analytic
          i s z =
        parameters.epsilon ^ (s * (d - 1)) *
          ((∑' definition511Class : Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            ∑' k : ℕ,
              definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k) +
          ∑' definition511Class : Definition511FError
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            ∑' k : ℕ,
              definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k) := by
        unfold definition533TargetTruncatedCorrelation
        exact boundary.reindexing.currentLayerCorrelation_eq_classFirstShifted
          decomposition analytic compatibility realBoundary
      _ = parameters.epsilon ^ (s * (d - 1)) *
            (∑' definition511Class : Definition511F
                (parameters.definition57ParametersAt i) (i.1 + 1) s,
              ∑' k : ℕ,
                definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
                  data i family sources (paperConfigurationToConfiguration z)
                    definition511Class k) +
          parameters.epsilon ^ (s * (d - 1)) *
            (∑' definition511Class : Definition511FError
                (parameters.definition57ParametersAt i) (i.1 + 1) s,
              ∑' k : ℕ,
                definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
                  data i family sources (paperConfigurationToConfiguration z)
                    definition511Class k) := by
        rw [mul_add]
      _ = (∑' index : Definition511FRemark513OrbitIndex
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition539RegularPostL1OrbitTerm data realBoundary i penrose z
              index) +
          ∑' index : Definition511FErrorRemark513OrbitIndex
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition512Equation533PhysicalActualErrorOrbit decomposition
              analytic compatibility realBoundary i family sources
                unsignedBlocks realizations actualAssembly z index := by
        rw [boundary.regular.outerClassFirstShifted_eq_flattenedRegularPostL1Orbit,
          boundary.actual.outerClassFirstShifted_eq_flattenedPhysicalActualErrorOrbit]

/-- The same construction immediately supplies the existing integrated
equation-(5.39) boundary after pointwise identification of the regular orbit
with the physical equation-(5.32) terms. -/
theorem toIntegratedBoundary
    (boundary : Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
      decomposition analytic compatibility realBoundary i family sources
        penrose unsignedBlocks realizations actualAssembly z)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512Equation539IntegratedBoundary data decomposition analytic
      i s penrose integrableFamily
        (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
          compatibility realBoundary i family sources unsignedBlocks
            realizations actualAssembly) z :=
  boundary.toPhysicalOrbitAssemblyBoundary.toIntegratedBoundary
    integrableFamily

end Definition539PhysicalConcreteSourceOrbitAssemblyBoundary

end

end Boltzmann.HardSphere
