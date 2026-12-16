module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalGlobalRegularSourceOrbitBridge
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootRealizedRegularSupportBridge
public import Boltzmann.HardSphere.Remark513Equation532Definition511RegularFinite

/-!
# Finite-summability provenance for regular equation-(5.39) orbits

The regular Definition-5.11 quotient is finite, and every normalized
nonroot-permutation fiber is finite.  Hence the complete dependent Remark-
5.13 regular orbit is summable directly by `Summable.of_finite`.

The two constructors below preserve the existing generic and support-aware
regular bridge APIs.  They retain every source, transport, support, and
post-`L1` premise and fill only the formerly explicit flattened-orbit
summability fields.  The concrete source assembly already stores the generic
global regular bridge itself, so it needs no third finite-summability adapter.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

namespace Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary

/-- Construct the generic global regular source-orbit bridge without a
separate flattened-orbit summability input.

The common source reindexing boundary and every fixed-class source-orbit
bridge remain explicit and unchanged. -/
noncomputable def of_finiteClasses
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    (reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (classBridge : ∀ definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
      Definition539PhysicalRegularSourceOrbitBridgeBoundary data realBoundary i
        family sources z penrose definition511Class) :
    Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary data
      realBoundary i family sources z penrose where
  reindexing := reindexing
  classBridge := classBridge
  orbit_summable := by
    letI : Finite
        (Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s) :=
      definition511F_finite
    exact Summable.of_finite

end Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary

namespace Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary

/-- Construct the support-aware paper-root regular bridge without a separate
flattened-target summability input.

The class-first source, aligned permutation transport, supported termwise
equality, off-support zero statement, Penrose-series compatibility, and
integral--series interchange boundary remain explicit and unchanged. -/
noncomputable def of_finiteClasses
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    (classFirst :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z))
    (realizedOrbitEquivChosenNormalizedPermutation :
      ∀ definition511Class k
        (supported :
          Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
            definition511Class k),
        NonrootLinePermutation
            (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
              ((classFirst.localOrbit definition511Class k supported)
                |>.representative.2)).representative.1 ≃
          NonrootLinePermutation
            (definition511FRemark513ChosenNormalizedRepresentative
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              definition511Class).1)
    (supportedPlacementFullTail_eq_nonrootPhysical :
      ∀ definition511Class k
        (supported :
          Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
            definition511Class k)
        (sourcePermutation : NonrootLinePermutation
          (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
            ((classFirst.localOrbit definition511Class k supported)
              |>.representative.2)).representative.1),
        definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
            data i family sources (paperConfigurationToConfiguration z)
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class + k)
            (classFirst.penroseBlock
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class + k))
            (classFirst.factorization
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class + k))
            (classFirst.localOrbit definition511Class k supported
              |>.representative.1)
            ((classFirst.localOrbit definition511Class k supported
              |>.fullOrbit).permutationToRealizedPlacement sourcePermutation) =
          ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
              (d := d) i definition511Class,
            definition539RegularPostL1OrbitUnweightedTailValue data i penrose
              definition511Class z
              (realizedOrbitEquivChosenNormalizedPermutation
                definition511Class k supported sourcePermutation)
              k nonroot ∂volume)
    (targetK_eq_zero_of_not_realizedSupport :
      ∀ definition511Class k,
        ¬ Definition538PhysicalPaperRootRealizedRegularClassTailSupport
            sources definition511Class k →
          definition539PhysicalPaperRootRealizedRegularTargetKTerm data
            i penrose z definition511Class k = 0)
    (penrose_tsum : ∀ definition511Class,
      Definition539RegularPostL1OrbitPenroseTsumCompatibility data realBoundary
        i penrose definition511Class z)
    (integralTsumBoundary : ∀ definition511Class permutation,
      Definition538IntegralTsumBoundary volume
        (fun k
          (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class) ↦
          definition539RegularPostL1OrbitTailSummand data i penrose
            definition511Class z permutation k nonroot)) :
    Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
      realBoundary i family sources z penrose where
  classFirst := classFirst
  realizedOrbitEquivChosenNormalizedPermutation :=
    realizedOrbitEquivChosenNormalizedPermutation
  supportedPlacementFullTail_eq_nonrootPhysical :=
    supportedPlacementFullTail_eq_nonrootPhysical
  targetK_eq_zero_of_not_realizedSupport :=
    targetK_eq_zero_of_not_realizedSupport
  penrose_tsum := penrose_tsum
  integralTsumBoundary := integralTsumBoundary
  flattenedTargetOrbit_summable := by
    letI : Finite
        (Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s) :=
      definition511F_finite
    exact Summable.of_finite

end Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary

end

end Boltzmann.HardSphere
