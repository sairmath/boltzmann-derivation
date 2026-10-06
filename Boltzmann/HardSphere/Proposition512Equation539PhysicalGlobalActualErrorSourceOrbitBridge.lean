module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalActualErrorSourceOrbitBridge

/-!
# Global actual equation-(5.17) source orbit endpoint for equation (5.39)

The fixed-class actual-error source bridge identifies each class-first
shifted source series with the complete finite nonroot-permutation fiber of
the source-derived physical actual-error orbit.  This file sums those
identities over every Definition-5.11 error class.

The source-side outer summability is supplied by the genuine integrated
equation-(5.38) reindexing boundary.  Flattening the dependent class and
permutation indices uses explicit summability of the complete actual orbit.
That summability may be derived independently from the unsigned upper orbit,
but no domination argument is used in the equality itself.

The endpoint is the actual equation-(5.17) `O1` source contribution.  It is
not the signed exact-error Penrose sum and not the unsigned upper-error sum.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Global actual-error source data -/

/-- Exact data needed to assemble the concrete actual-error source over all
Definition-5.11 error classes. -/
structure Definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary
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
    (z : PaperConfiguration d s) : Type where
  /-- Global source normalization, Fubini, and class-first shifted
  reindexing data. -/
  reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
    data i family sources (paperConfigurationToConfiguration z)
  /-- The exact source-to-orbit bridge for every error class. -/
  classBridge : ∀ definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    Definition539PhysicalActualErrorSourceOrbitBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z definition511Class
  /-- Genuine summability of the complete flattened source-derived physical
  actual-error orbit. -/
  orbit_summable : Definition512Equation533ActualErrorOrbitSummable
    (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
      compatibility realBoundary i family sources unsignedBlocks realizations
        assembly) z

namespace Definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary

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
    Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations}
  {z : PaperConfiguration d s}

/-! ## Flattened actual-error endpoint -/

/-- The outer class-first concrete actual-error source series is exactly the
single flattened source-derived physical actual-error orbit of equation
(5.39).

The unique root epsilon factor is distributed through a genuinely summable
source family.  Unsupported classes are already handled by each fixed-class
bridge, and dependent-orbit flattening uses the explicit full-orbit
summability field. -/
theorem outerClassFirstShifted_eq_flattenedPhysicalActualErrorOrbit
    (boundary : Definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary
      data decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z) :
    parameters.epsilon ^ (s * (d - 1)) *
        (∑' definition511Class : Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' k : ℕ,
            definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
              data i family sources (paperConfigurationToConfiguration z)
                definition511Class k) =
      ∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition512Equation533PhysicalActualErrorOrbit decomposition analytic
          compatibility realBoundary i family sources unsignedBlocks
            realizations assembly z index := by
  calc
    parameters.epsilon ^ (s * (d - 1)) *
          (∑' definition511Class : Definition511FError
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            ∑' k : ℕ,
              definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k) =
        ∑' definition511Class : Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          parameters.epsilon ^ (s * (d - 1)) *
            ∑' k : ℕ,
              definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k :=
      (boundary.reindexing.actualError_classFirstShifted_summable.tsum_mul_left
        (parameters.epsilon ^ (s * (d - 1)))).symm
    _ = ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' permutation : NonrootLinePermutation
            (definition511FErrorRemark513ChosenNormalizedRepresentative
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              definition511Class).1,
          definition512Equation533PhysicalActualErrorOrbit decomposition
            analytic compatibility realBoundary i family sources
              unsignedBlocks realizations assembly z
                ⟨definition511Class, permutation⟩ := by
      apply tsum_congr
      intro definition511Class
      calc
        parameters.epsilon ^ (s * (d - 1)) *
              ∑' k : ℕ,
                definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
                  data i family sources (paperConfigurationToConfiguration z)
                    definition511Class k =
            ∑ permutation : NonrootLinePermutation
                (definition511FErrorRemark513ChosenNormalizedRepresentative
                  (parameters.definition57ParametersAt i) (i.1 + 1) s
                  definition511Class).1,
              definition512Equation533PhysicalActualErrorOrbit decomposition
                analytic compatibility realBoundary i family sources
                  unsignedBlocks realizations assembly z
                    ⟨definition511Class, permutation⟩ :=
          (boundary.classBridge
            definition511Class).shiftedSourceSeries_eq_physicalActualErrorOrbitFiber
        _ = ∑' permutation : NonrootLinePermutation
              (definition511FErrorRemark513ChosenNormalizedRepresentative
                (parameters.definition57ParametersAt i) (i.1 + 1) s
                definition511Class).1,
            definition512Equation533PhysicalActualErrorOrbit decomposition
              analytic compatibility realBoundary i family sources
                unsignedBlocks realizations assembly z
                  ⟨definition511Class, permutation⟩ := by
          rw [tsum_fintype]
    _ = ∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition512Equation533PhysicalActualErrorOrbit decomposition analytic
          compatibility realBoundary i family sources unsignedBlocks
            realizations assembly z index :=
      boundary.orbit_summable.tsum_sigma.symm

end Definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary

end

end Boltzmann.HardSphere
