module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalRegularSourceCoupledPlacementBridge
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalTailOrbitPostL1Bridge

/-!
# Regular source endpoint on one equation-(5.39) orbit fiber

The concrete regular source has already been shifted to
`n = (|M|_p-s)+k` and connected placementwise to the coupled physical
equation-(5.38) term.  The existing tail-orbit post-`L1` bridge identifies the
series of the resulting collapsed fixed-ambient integrals with the complete
finite nonroot-permutation fiber in equation (5.39).

This file composes those two statements for one regular Definition-5.11
class.  Its boundary stores only the source-specific Penrose block, strict
factorization, and placement bridge at every `k`; the global equation-(5.38)
reindexing boundary and the existing post-`L1` orbit bridge remain visible as
separate fields.

The factor `1 / (|M|_p-s)!` is preserved inside the collapsed orbit theorem,
and the root factor `epsilon^(s(d-1))` occurs exactly once.  No placement
constancy, signed-error, actual-error, upper-error, outer-class, or complete
equation-(5.39) claim is made.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Source data over one fixed regular class -/

/-- The remaining source-specific data needed to feed the concrete shifted
regular source into an existing physical tail-orbit post-`L1` bridge.

Every placement bridge uses exactly the configuration family stored by
`postL1Bridge`; consequently its covariance field can be supplied directly
to the core source-to-collapsed theorem without a second configuration
choice. -/
structure Definition539PhysicalRegularSourceOrbitBridgeBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) where
  /-- The global integrated equation-(5.37)--(5.38) reindexing boundary at
  the zero-based form of the displayed paper root configuration. -/
  reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
    data i family sources (paperConfigurationToConfiguration z)
  /-- The already constructed physical collapsed-tail bridge to the complete
  finite permutation fiber of this Definition-5.11 class. -/
  postL1Bridge : Definition539PhysicalRegularTailOrbitPostL1BridgeBoundary
    data realBoundary i penrose definition511Class z
  /-- The source-specific retained Penrose block in every shifted ambient
  sector. -/
  penroseBlock : ∀ k : ℕ,
    Definition510Equation517PhysicalRegularRetainedClass
        (s + (definition537Definition511FParticleCount
          definition511Class - s + k))
        (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator
        (Definition51FullConfiguration d
          (s + (definition537Definition511FParticleCount
            definition511Class - s + k)))
  /-- The strict finite equation-(5.6) source factorization at every shifted
  ambient index. -/
  factorization : ∀ k : ℕ,
    Definition537PhysicalRegularSourceFactorizationFamilyBoundary
      data i family sources
        (definition537Definition511FParticleCount definition511Class - s + k)
        (penroseBlock k)
  /-- The two-field placementwise source-to-coupled bridge at every `k`, on
  exactly the configuration family used by `postL1Bridge`. -/
  placementBridge : ∀ k : ℕ,
    Definition538PhysicalRegularSourceCoupledPlacementBridgeBoundary
      data i family sources (paperConfigurationToConfiguration z) penrose
        definition511Class k (penroseBlock k) (factorization k)
        postL1Bridge.configurations

namespace Definition539PhysicalRegularSourceOrbitBridgeBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : PaperConfiguration d s}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511F
    (parameters.definition57ParametersAt i) (i.1 + 1) s}

/-! ## Exact fixed-class endpoint -/

/-- The concrete shifted regular source series of one Definition-5.11 class
is exactly its complete finite equation-(5.39) permutation fiber.

Each fixed-`k` equality is the core source-to-collapsed theorem, using the
existing orbit covariance at that nonroot point.  The final step is precisely
`classwise_tsumIntegral_endpoint`; no additional integral--series interchange
or factorial manipulation is performed here. -/
theorem shiftedSourceSeries_eq_regularPostL1OrbitFiber
    (bridge : Definition539PhysicalRegularSourceOrbitBridgeBoundary data
      realBoundary i family sources z penrose definition511Class) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∑' k : ℕ,
          definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
            data i family sources (paperConfigurationToConfiguration z)
              definition511Class k =
      ∑ permutation : NonrootLinePermutation
          (definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          ⟨definition511Class, permutation⟩ := by
  calc
    parameters.epsilon ^ (s * (d - 1)) *
          ∑' k : ℕ,
            definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
              data i family sources (paperConfigurationToConfiguration z)
                definition511Class k =
        parameters.epsilon ^ (s * (d - 1)) *
          ∑' k : ℕ,
            ∫ nonroot : Definition538PhysicalRegularSourceNonrootConfiguration
                (d := d) i definition511Class,
              definition538PhysicalRegularCollapsedFixedAmbientTerm data i
                penrose definition511Class
                (bridge.postL1Bridge.configurations nonroot)
                (definition537Definition511FParticleCount
                    definition511Class - s + k)
              ∂volume := by
      congr 1
      apply tsum_congr
      intro k
      exact
        (bridge.placementBridge k).shiftedSourceTerm_eq_integral_collapsedFixedAmbient
          (bridge.reindexing.integration
            (definition537Definition511FParticleCount definition511Class - s + k))
          (fun nonroot ↦ bridge.postL1Bridge.covariance nonroot k)
    _ = ∑ permutation : NonrootLinePermutation
          (definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          ⟨definition511Class, permutation⟩ :=
      bridge.postL1Bridge.classwise_tsumIntegral_endpoint

end Definition539PhysicalRegularSourceOrbitBridgeBoundary

end

end Boltzmann.HardSphere
