module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRegularCanonicalNormalizationTransportProvenance
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRegularPenroseIntegralInterchange

/-!
# Integrated regular supported-placement reduction

This module replaces the old pointwise removal of the complementary flow by
one paper-ordered integrated seam.  That seam is intended to be discharged by
the placement-local full-flow equation-(5.6), fixed-retained `L1` invariance,
and retained-lift/physical-chart coherence.  Once it is supplied, the concrete
factorized equation-(5.29) Penrose theorem commutes the fixed-`k` integral
automatically.

No pointwise complementary-flow removal, finite-cardinality replacement,
orbit constancy, or aggregate-to-termwise cancellation is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private noncomputable def integratedTargetPermutation
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
    (classFirst : Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ)
    (supported : Definition538PhysicalPaperRootRealizedRegularClassTailSupport
      sources definition511Class k)
    (sourcePermutation : NonrootLinePermutation
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        ((classFirst.localOrbit definition511Class k supported)
          |>.representative.2)).representative.1) :
    NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1 :=
  regularCanonicalNormalizationPermutationTransport
    (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
      ((classFirst.localOrbit definition511Class k supported)
        |>.representative.2)) sourcePermutation

/-- The exact integrated seam left by the paper-ordered full-flow, `L1`, and
retained-chart steps.  The two concrete Penrose provenance fields are kept
separate because they alone discharge the later integral interchange. -/
structure Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
    (classFirst : Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ)
    (supported : Definition538PhysicalPaperRootRealizedRegularClassTailSupport
      sources definition511Class k)
    (sourcePermutation : NonrootLinePermutation
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        ((classFirst.localOrbit definition511Class k supported)
          |>.representative.2)).representative.1) : Prop where
  truncated_eq :
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    let molecule := definition57ExactFToOneLayerMolecule
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative
    ∀ configuration,
      realization.truncatedFactors.multiplier molecule configuration =
        (realization.associated molecule).moleculeIndicator configuration
  supportInjective :
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    let molecule := definition57ExactFToOneLayerMolecule
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative
    (realization.associated molecule).supportInjectiveAtTau
  supportedPlacementIntegral_eq_iteratedChartedPenroseIntegral :
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    let normalized := definition539RegularOrbitExactRepresentative_normalized
      ⟨definition511Class, targetPermutation⟩
    let molecule := definition57ExactFToOneLayerMolecule
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative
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
        ((classFirst.localOrbit definition511Class k supported).fullOrbit
          |>.permutationToRealizedPlacement sourcePermutation) =
      ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class,
        ∫ tail : Boltzmann.Configuration d k,
          definition57ChartedPenroseOperator
              realization.toPresentation.artificialPenroseOperator molecule
              (remark513PhysicalNormalizedLineLabeling
                representative.1 normalized)
            (fun retainedConfiguration ↦
              definition48TruncatedSignedSectorDensity
                (data.sector
                  (representative.1.data.incidence.lineCount + k))
                (data.initial
                  (representative.1.data.incidence.lineCount + k))
                (definition48PreviousLayerOfFin i)
                (Boltzmann.Statistical.appendConfiguration
                  retainedConfiguration tail))
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling
                representative.1 normalized)
              (remark513PaperConfigurationToMoleculeRoot representative.1 s
                (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
                  (parameters.definition57ParametersAt i) (i.1 + 1) s
                  representative)
                z,
              nonroot)) ∂volume ∂volume

namespace Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
    {classFirst : Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z)}
    {realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    {supported : Definition538PhysicalPaperRootRealizedRegularClassTailSupport
      sources definition511Class k}
    {sourcePermutation : NonrootLinePermutation
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        ((classFirst.localOrbit definition511Class k supported)
          |>.representative.2)).representative.1}

/-- The integrated seam and the two exact equation-(5.29) provenance facts
imply the existing supported-placement equality, without a pointwise
complementary-flow-removal premise. -/
theorem to_supportedPlacementFullTail_eq_nonrootPhysical
    (boundary :
      Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary
        classFirst realization definition511Class k supported
          sourcePermutation) :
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
        ((classFirst.localOrbit definition511Class k supported).fullOrbit
          |>.permutationToRealizedPlacement sourcePermutation) =
      ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class,
        definition539RegularPostL1OrbitUnweightedTailValue data i
          realization.toPresentation.artificialPenroseOperator
          definition511Class z
          (regularCanonicalNormalizationPermutationTransport
            (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
              ((classFirst.localOrbit definition511Class k supported)
                |>.representative.2)) sourcePermutation)
          k nonroot ∂volume := by
  let targetPermutation := integratedTargetPermutation classFirst
    definition511Class k supported sourcePermutation
  let representative := definition539RegularOrbitExactRepresentative
    ⟨definition511Class, targetPermutation⟩
  let normalized := definition539RegularOrbitExactRepresentative_normalized
    ⟨definition511Class, targetPermutation⟩
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  rw [boundary.supportedPlacementIntegral_eq_iteratedChartedPenroseIntegral]
  apply integral_congr_ae
  filter_upwards with nonroot
  change
    (∫ tail : Boltzmann.Configuration d k,
      definition57ChartedPenroseOperator
          realization.toPresentation.artificialPenroseOperator molecule
          (remark513PhysicalNormalizedLineLabeling
            representative.1 normalized)
        (fun retainedConfiguration ↦
          definition48TruncatedSignedSectorDensity
            (data.sector
              (representative.1.data.incidence.lineCount + k))
            (data.initial
              (representative.1.data.incidence.lineCount + k))
            (definition48PreviousLayerOfFin i)
            (Boltzmann.Statistical.appendConfiguration
              retainedConfiguration tail))
        (assembleMoleculeConfiguration
          (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
          (remark513PaperConfigurationToMoleculeRoot representative.1 s
            (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              representative)
            z,
          nonroot)) ∂volume) = _
  rw [realization.integral_chartedArtificialPenroseOperator_eq_of_supportInjective
    molecule
    (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
    boundary.truncated_eq boundary.supportInjective volume
    (fun retainedConfiguration tail ↦
      definition48TruncatedSignedSectorDensity
        (data.sector (representative.1.data.incidence.lineCount + k))
        (data.initial (representative.1.data.incidence.lineCount + k))
        (definition48PreviousLayerOfFin i)
        (Boltzmann.Statistical.appendConfiguration retainedConfiguration tail))]
  rfl

end Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary

end

end Boltzmann.HardSphere
