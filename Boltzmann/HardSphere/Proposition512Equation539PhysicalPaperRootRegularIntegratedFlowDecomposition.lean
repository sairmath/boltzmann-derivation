module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootRegularIntegratedSupportedPlacement

/-!
# Integrated-flow decomposition of the regular supported-placement seam

This module separates the integrated regular supported-placement seam into
the two paper-ordered residuals that occur before equation (5.39):

* an exact equality from the supported factorized source integral to the
  normalized charted Penrose expression whose input still contains the
  complementary flow; and
* fixed-retained integral preservation for that complementary-flow input.

The first field is the explicit equivalence bridge where placement-local
equation-(5.6) `FullFlow`, retained lift, fixed-root splitting, normalization,
and volume transport must be constructed.  It does not remove the flow.  The
second field is the normalized integral-level form of Proposition 4.5(4); it
does not assert pointwise equality.  The concrete equation-(5.29) theorem
then commutes the fixed-`k` tail integral on both sides automatically.

No pointwise complementary-flow removal, arbitrary-linear-operator
continuity, finite-cardinality replacement, orbit constancy, or aggregate
cancellation is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private noncomputable def integratedFlowTargetPermutation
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

/-- The exact two-stage decomposition of one integrated supported placement.

`sourceIntegral_eq_iteratedChartedComplementFlow` is the full-flow,
retained-lift, and coordinate equivalence before `L1`.
`complementFlowTailIntegral_eq_unflowed` is the fixed-retained `L1` identity
after those coordinates have been normalized.  Its universal retained
argument is required because the Penrose operator evaluates its input at
retained configurations other than the displayed output point. -/
structure Definition539PhysicalPaperRootRegularIntegratedFlowDecompositionBoundary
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
          |>.representative.2)).representative.1)
    (complementFlowInput :
      let targetPermutation :=
        regularCanonicalNormalizationPermutationTransport
          (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
            ((classFirst.localOrbit definition511Class k supported)
              |>.representative.2)) sourcePermutation
      let representative := definition539RegularOrbitExactRepresentative
        ⟨definition511Class, targetPermutation⟩
      Boltzmann.Configuration d representative.1.data.incidence.lineCount →
        Boltzmann.Configuration d k → ℝ) : Prop where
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
  sourceIntegral_eq_iteratedChartedComplementFlow :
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
              complementFlowInput retainedConfiguration tail)
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling
                representative.1 normalized)
              (remark513PaperConfigurationToMoleculeRoot representative.1 s
                (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
                  (parameters.definition57ParametersAt i) (i.1 + 1) s
                  representative)
                z,
              nonroot)) ∂volume ∂volume
  complementFlowTailIntegral_eq_unflowed :
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    ∀ retainedConfiguration : Boltzmann.Configuration d
        representative.1.data.incidence.lineCount,
      (∫ tail : Boltzmann.Configuration d k,
          complementFlowInput retainedConfiguration tail ∂volume) =
        ∫ tail : Boltzmann.Configuration d k,
          definition48TruncatedSignedSectorDensity
            (data.sector
              (representative.1.data.incidence.lineCount + k))
            (data.initial
              (representative.1.data.incidence.lineCount + k))
            (definition48PreviousLayerOfFin i)
            (Boltzmann.Statistical.appendConfiguration
              retainedConfiguration tail) ∂volume

namespace
  Definition539PhysicalPaperRootRegularIntegratedFlowDecompositionBoundary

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
    {complementFlowInput :
      let targetPermutation :=
        regularCanonicalNormalizationPermutationTransport
          (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
            ((classFirst.localOrbit definition511Class k supported)
              |>.representative.2)) sourcePermutation
      let representative := definition539RegularOrbitExactRepresentative
        ⟨definition511Class, targetPermutation⟩
      Boltzmann.Configuration d representative.1.data.incidence.lineCount →
        Boltzmann.Configuration d k → ℝ}

/-- The decomposed full-flow and fixed-retained `L1` facts construct the
existing integrated supported-placement boundary.  The concrete
equation-(5.29) theorem performs the two required tail-integral commutations;
neither commutation is an additional field. -/
theorem toIntegratedSupportedPlacementBoundary
    (decomposition :
      Definition539PhysicalPaperRootRegularIntegratedFlowDecompositionBoundary
        classFirst realization definition511Class k supported
          sourcePermutation complementFlowInput) :
    Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary
      classFirst realization definition511Class k supported
        sourcePermutation where
  truncated_eq := decomposition.truncated_eq
  supportInjective := decomposition.supportInjective
  supportedPlacementIntegral_eq_iteratedChartedPenroseIntegral := by
    let targetPermutation := integratedFlowTargetPermutation classFirst
      definition511Class k supported sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    let normalized := definition539RegularOrbitExactRepresentative_normalized
      ⟨definition511Class, targetPermutation⟩
    let molecule := definition57ExactFToOneLayerMolecule
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative
    rw [decomposition.sourceIntegral_eq_iteratedChartedComplementFlow]
    apply integral_congr_ae
    filter_upwards with nonroot
    let output := assembleMoleculeConfiguration
      (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
      (remark513PaperConfigurationToMoleculeRoot representative.1 s
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
        z,
      nonroot)
    calc
      (∫ tail : Boltzmann.Configuration d k,
          definition57ChartedPenroseOperator
              realization.toPresentation.artificialPenroseOperator molecule
              (remark513PhysicalNormalizedLineLabeling
                representative.1 normalized)
            (fun retainedConfiguration ↦
              complementFlowInput retainedConfiguration tail)
            output ∂volume) =
          definition57ChartedPenroseOperator
              realization.toPresentation.artificialPenroseOperator molecule
              (remark513PhysicalNormalizedLineLabeling
                representative.1 normalized)
            (fun retainedConfiguration ↦
              ∫ tail : Boltzmann.Configuration d k,
                complementFlowInput retainedConfiguration tail
                  ∂volume)
            output :=
        realization.integral_chartedArtificialPenroseOperator_eq_of_supportInjective
          molecule
          (remark513PhysicalNormalizedLineLabeling
            representative.1 normalized)
          decomposition.truncated_eq decomposition.supportInjective volume
          complementFlowInput output
      _ = definition57ChartedPenroseOperator
              realization.toPresentation.artificialPenroseOperator molecule
              (remark513PhysicalNormalizedLineLabeling
                representative.1 normalized)
            (fun retainedConfiguration ↦
              ∫ tail : Boltzmann.Configuration d k,
                definition48TruncatedSignedSectorDensity
                  (data.sector
                    (representative.1.data.incidence.lineCount + k))
                  (data.initial
                    (representative.1.data.incidence.lineCount + k))
                  (definition48PreviousLayerOfFin i)
                  (Boltzmann.Statistical.appendConfiguration
                    retainedConfiguration tail) ∂volume)
            output := by
        exact congrArg
          (fun input : Definition57Function (Boltzmann.Configuration d
              representative.1.data.incidence.lineCount) ↦
            definition57ChartedPenroseOperator
              realization.toPresentation.artificialPenroseOperator molecule
              (remark513PhysicalNormalizedLineLabeling
                representative.1 normalized)
              input output)
          (funext fun retainedConfiguration ↦
            decomposition.complementFlowTailIntegral_eq_unflowed
              retainedConfiguration)
      _ = ∫ tail : Boltzmann.Configuration d k,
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
            output ∂volume := by
        symm
        exact
          realization.integral_chartedArtificialPenroseOperator_eq_of_supportInjective
            molecule
            (remark513PhysicalNormalizedLineLabeling
              representative.1 normalized)
            decomposition.truncated_eq decomposition.supportInjective volume
            (fun retainedConfiguration tail ↦
              definition48TruncatedSignedSectorDensity
                (data.sector
                  (representative.1.data.incidence.lineCount + k))
                (data.initial
                  (representative.1.data.incidence.lineCount + k))
                (definition48PreviousLayerOfFin i)
                (Boltzmann.Statistical.appendConfiguration
                  retainedConfiguration tail))
            output

end
  Definition539PhysicalPaperRootRegularIntegratedFlowDecompositionBoundary

end

end Boltzmann.HardSphere
