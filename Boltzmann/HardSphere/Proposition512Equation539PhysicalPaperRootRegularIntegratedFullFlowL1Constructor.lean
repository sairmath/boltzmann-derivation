module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootRegularIntegratedFlowDecomposition
public import Boltzmann.HardSphere.Proposition512Equation538ComplementFlowL1
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Full-flow and fixed-retained L1 constructor for the integrated regular seam

This module constructs the two-stage integrated-flow decomposition from a
placement-local equation-(5.6) full-flow bridge, an exact retained lift,
literal measure-preserving coordinate charts, and fixed-retained slice
integrability.  The source integrability already stored by the class-first
boundary supplies genuine product Fubini.  Proposition 4.5(4) then removes
the complementary flow only after integration over its selected coordinates.

The resulting decomposition is passed through the existing concrete
equation-(5.29) constructor.  No pointwise complementary-flow removal,
arbitrary-linear-operator continuity, orbit constancy, or cardinality-based
coordinate choice is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem regularComplementFlowMap_eq_extendedPartialFlowMap
    {d N ell s : ℕ} {epsilon : ℝ} {tau : NNReal}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters)
    (time : NNReal) :
    definition510Equation517PhysicalRegularComplementFlowMap
        truncated retained time =
      definition51ExtendedPartialFlowMap truncated.partialDynamics
        (definition538PhysicalRetainedComplementParticleSubset retained.1)
        time := by
  change definition510Equation517PhysicalRegularComplementFlowMap
      truncated retained time =
    definition538PhysicalRetainedComplementFlowMap
      truncated retained.1 time
  rcases retained with ⟨retainedClass, isRegular⟩
  revert isRegular
  refine Quotient.inductionOn retainedClass ?_
  intro representative isRegular
  rfl

private noncomputable def integratedFullFlowL1TargetPermutation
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

/-- The exact lower boundary which constructs both residuals of the
integrated-flow decomposition.

`fullTailChart` and `source_coordinate` express the paper-root full-tail
integral in the target retained/tail coordinates.  `retainedLift` identifies
the quotient-level retained block with the concrete charted equation-(5.29)
operator.  The selected-tail chart, merge square, and slice integrability
are precisely the inputs needed for fixed-retained Proposition 4.5(4). -/
structure Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary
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
          |>.representative.2)).representative.1) : Type where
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
  fullFlow :
    let n := definition538PhysicalPaperRootRegularNonrootCount
      definition511Class + k
    let placement :=
      ((classFirst.localOrbit definition511Class k supported).fullOrbit
        |>.permutationToRealizedPlacement sourcePermutation)
    let retained :=
      definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        placement
    Definition510Equation517PhysicalPaperRootRegularFullFlowBridge
      ((classFirst.factorization n).atRetained retained)
  ambient :
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    Boltzmann.Configuration d representative.1.data.incidence.lineCount →
      Boltzmann.Configuration d k →
      Definition51FullConfiguration d
        (s + (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k))
  fullTailChart :
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    Boltzmann.Configuration d
        (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k) ≃ᵐ
      (MoleculeNonrootConfiguration d representative.1.data ×
        Boltzmann.Configuration d k)
  fullTailChart_measurePreserving :
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    MeasurePreserving fullTailChart
      (volume : Measure (Boltzmann.Configuration d
        (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k)))
      ((volume : Measure
          (MoleculeNonrootConfiguration d representative.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k)))
  source_coordinate :
    let n := definition538PhysicalPaperRootRegularNonrootCount
      definition511Class + k
    let placement :=
      ((classFirst.localOrbit definition511Class k supported).fullOrbit
        |>.permutationToRealizedPlacement sourcePermutation)
    let retained :=
      definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        placement
    let localFactorization := (classFirst.factorization n).atRetained retained
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    let normalized := definition539RegularOrbitExactRepresentative_normalized
      ⟨definition511Class, targetPermutation⟩
    let rootLabels :=
      definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative
    ∀ fullTail,
      definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
          data i family sources (paperConfigurationToConfiguration z) n
          (classFirst.penroseBlock n) (classFirst.factorization n) placement
          fullTail =
        localFactorization.supportedFactorizedOperator
          (definition536PreviousSignedSectorDensity data i (s + n))
          (ambient
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling
                representative.1 normalized)
              (remark513PaperConfigurationToMoleculeRoot representative.1 s
                rootLabels z,
                (fullTailChart fullTail).1))
            (fullTailChart fullTail).2)
  retainedLift :
    let n := definition538PhysicalPaperRootRegularNonrootCount
      definition511Class + k
    let placement :=
      ((classFirst.localOrbit definition511Class k supported).fullOrbit
        |>.permutationToRealizedPlacement sourcePermutation)
    let retained :=
      definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        placement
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
    ∀ (g : Definition51FullConfiguration d (s + n) → ℝ)
      (output : Boltzmann.Configuration d
        representative.1.data.incidence.lineCount)
      (tail : Boltzmann.Configuration d k),
      (classFirst.penroseBlock n retained.1) g (ambient output tail) =
        definition57ChartedPenroseOperator
            realization.toPresentation.artificialPenroseOperator molecule
            (remark513PhysicalNormalizedLineLabeling
              representative.1 normalized)
          (fun input ↦ g (ambient input tail)) output
  tailChart :
    let placement :=
      ((classFirst.localOrbit definition511Class k supported).fullOrbit
        |>.permutationToRealizedPlacement sourcePermutation)
    let retained :=
      definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        placement
    Definition51PartialConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset retained.1.1)
      ≃ᵐ Boltzmann.Configuration d k
  tailChart_measurePreserving :
    let placement :=
      ((classFirst.localOrbit definition511Class k supported).fullOrbit
        |>.permutationToRealizedPlacement sourcePermutation)
    let retained :=
      definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        placement
    MeasurePreserving tailChart
      (volume : Measure (Definition51PartialConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset retained.1.1)))
      (volume : Measure (Boltzmann.Configuration d k))
  retainedChart :
    let placement :=
      ((classFirst.localOrbit definition511Class k supported).fullOrbit
        |>.permutationToRealizedPlacement sourcePermutation)
    let retained :=
      definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        placement
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    Boltzmann.Configuration d representative.1.data.incidence.lineCount →
      Definition51ComplementConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset retained.1.1)
  merge_eq_ambient :
    let placement :=
      ((classFirst.localOrbit definition511Class k supported).fullOrbit
        |>.permutationToRealizedPlacement sourcePermutation)
    let retained :=
      definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        placement
    ∀ selected input,
      definition51MergeConfiguration
          (definition538PhysicalRetainedComplementParticleSubset retained.1.1)
          selected (retainedChart input) =
        ambient input (tailChart selected)
  slice_integrable :
    let n := definition538PhysicalPaperRootRegularNonrootCount
      definition511Class + k
    let placement :=
      ((classFirst.localOrbit definition511Class k supported).fullOrbit
        |>.permutationToRealizedPlacement sourcePermutation)
    let retained :=
      definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        placement
    ∀ input,
      Integrable
        (definition538SelectedSlice
          (definition538PhysicalRetainedComplementParticleSubset retained.1.1)
          (definition536PreviousSignedSectorDensity data i (s + n))
          (retainedChart input))
  density_coherence :
    let n := definition538PhysicalPaperRootRegularNonrootCount
      definition511Class + k
    let targetPermutation :=
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)) sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    ∀ input tail,
      definition536PreviousSignedSectorDensity data i (s + n)
          (ambient input tail) =
        definition48TruncatedSignedSectorDensity
          (data.sector
            (representative.1.data.incidence.lineCount + k))
          (data.initial
            (representative.1.data.incidence.lineCount + k))
          (definition48PreviousLayerOfFin i)
          (Boltzmann.Statistical.appendConfiguration input tail)

namespace Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary

variable
    {d s : ℕ} {parameters : Definition48Parameters}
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

/-- Construct the integrated supported-placement boundary in the paper's
order: source coordinate split, equation-(5.6), retained lift,
fixed-retained `L1`, and finally the two concrete equation-(5.29) integral
commutations supplied by the decomposition module. -/
theorem toIntegratedSupportedPlacementBoundary
    (boundary :
      Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary
        classFirst realization definition511Class k supported
          sourcePermutation) :
    Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary
      classFirst realization definition511Class k supported
        sourcePermutation := by
  let n := definition538PhysicalPaperRootRegularNonrootCount
    definition511Class + k
  let placement :=
    ((classFirst.localOrbit definition511Class k supported).fullOrbit
      |>.permutationToRealizedPlacement sourcePermutation)
  let retained :=
    definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
      placement
  let localFactorization := (classFirst.factorization n).atRetained retained
  let targetPermutation := integratedFullFlowL1TargetPermutation classFirst
    definition511Class k supported sourcePermutation
  let representative := definition539RegularOrbitExactRepresentative
    ⟨definition511Class, targetPermutation⟩
  let normalized := definition539RegularOrbitExactRepresentative_normalized
    ⟨definition511Class, targetPermutation⟩
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  let labels := remark513PhysicalNormalizedLineLabeling
    representative.1 normalized
  let rootLabels :=
    definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  let density := definition536PreviousSignedSectorDensity data i (s + n)
  let flowMap := definition510Equation517PhysicalRegularComplementFlowMap
    (family.truncated (s + n)) retained.1 parameters.tau
  let flowed := definition55FlowOperator flowMap density
    (boundary.fullFlow.complementFlowSummable density)
  let charted := definition57ChartedPenroseOperator
    realization.toPresentation.artificialPenroseOperator molecule labels
  let outputConfiguration := fun nonroot :
      MoleculeNonrootConfiguration d representative.1.data ↦
    assembleMoleculeConfiguration labels
      (remark513PaperConfigurationToMoleculeRoot representative.1 s
        rootLabels z, nonroot)

  letI : SigmaFinite (volume : Measure
      (MoleculeNonrootConfiguration d representative.1.data)) := by
    change SigmaFinite (Measure.pi
      (fun _ : NonrootLine representative.1.data.layers ↦
        (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : NonrootLine representative.1.data.layers ↦
        (volume : Measure (Boltzmann.PhasePoint d)))
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d k)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d)))

  have sourceIntegrable : Integrable
      (definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
        data i family sources (paperConfigurationToConfiguration z) n
        (classFirst.penroseBlock n) (classFirst.factorization n) placement) :=
    (classFirst.integration n)
      |>.supportedFactorizedRetainedSourceTailTerm_integrable
        definition511Class
        (classFirst.localOrbit definition511Class k supported
          |>.representative.1)
        placement

  let factorizedOnProduct :
      MoleculeNonrootConfiguration d representative.1.data ×
          Boltzmann.Configuration d k → ℝ :=
    fun parts ↦
      localFactorization.supportedFactorizedOperator density
        (boundary.ambient (outputConfiguration parts.1) parts.2)
  have factorizedCompIntegrable : Integrable
      (factorizedOnProduct ∘ boundary.fullTailChart) := by
    apply sourceIntegrable.congr
    filter_upwards with fullTail
    exact boundary.source_coordinate fullTail
  have factorizedProductIntegrable : Integrable factorizedOnProduct
      ((volume : Measure
          (MoleculeNonrootConfiguration d representative.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) :=
    (boundary.fullTailChart_measurePreserving.integrable_comp_emb
      boundary.fullTailChart.measurableEmbedding).mp factorizedCompIntegrable

  have sourceIntegral_eq_factorizedProduct :
      definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources (paperConfigurationToConfiguration z) n
          (classFirst.penroseBlock n) (classFirst.factorization n)
          (classFirst.localOrbit definition511Class k supported
            |>.representative.1) placement =
        ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
          ∫ tail : Boltzmann.Configuration d k,
            factorizedOnProduct (nonroot, tail) ∂volume ∂volume := by
    change (∫ fullTail,
      definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
        data i family sources (paperConfigurationToConfiguration z) n
        (classFirst.penroseBlock n) (classFirst.factorization n) placement
        fullTail ∂volume) = _
    calc
      _ = ∫ fullTail, factorizedOnProduct (boundary.fullTailChart fullTail)
          ∂volume := by
        apply integral_congr_ae
        filter_upwards with fullTail
        exact boundary.source_coordinate fullTail
      _ = ∫ parts, factorizedOnProduct parts
          ∂((volume : Measure
              (MoleculeNonrootConfiguration d representative.1.data)).prod
            (volume : Measure (Boltzmann.Configuration d k))) :=
        boundary.fullTailChart_measurePreserving.integral_comp'
          factorizedOnProduct
      _ = ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
          ∫ tail : Boltzmann.Configuration d k,
            factorizedOnProduct (nonroot, tail) ∂volume ∂volume :=
        integral_prod factorizedOnProduct factorizedProductIntegrable

  have fixedRetainedL1 : ∀ input : Boltzmann.Configuration d
      representative.1.data.incidence.lineCount,
      (∫ tail : Boltzmann.Configuration d k,
        flowed (boundary.ambient input tail) ∂volume) =
      ∫ tail : Boltzmann.Configuration d k,
        density (boundary.ambient input tail) ∂volume := by
    intro input
    let lambda := definition538PhysicalRetainedComplementParticleSubset
      retained.1.1
    have flowMap_eq : flowMap =
        definition51ExtendedPartialFlowMap
          (family.truncated (s + n)).partialDynamics lambda parameters.tau :=
      regularComplementFlowMap_eq_extendedPartialFlowMap
        (family.truncated (s + n)) retained.1 parameters.tau
    have selectedEq :=
      definition538_extendedPartialFlow_fixedComplement_integral_eq
        data i (family.truncated (s + n)) (family.compatibility (s + n))
        lambda density
        (flowMap_eq ▸ boundary.fullFlow.complementFlowSummable density)
        (boundary.retainedChart input) (boundary.slice_integrable input)
    have flowedTailTransport :
        (∫ selected : Definition51PartialConfiguration d lambda,
          flowed (definition51MergeConfiguration lambda selected
            (boundary.retainedChart input)) ∂volume) =
        ∫ tail : Boltzmann.Configuration d k,
          flowed (boundary.ambient input tail) ∂volume := by
      calc
        _ = ∫ selected : Definition51PartialConfiguration d lambda,
            flowed (boundary.ambient input (boundary.tailChart selected))
              ∂volume := by
          apply integral_congr_ae
          filter_upwards with selected
          rw [boundary.merge_eq_ambient selected input]
        _ = _ := boundary.tailChart_measurePreserving.integral_comp'
          (fun tail ↦ flowed (boundary.ambient input tail))
    have densityTailTransport :
        (∫ selected : Definition51PartialConfiguration d lambda,
          density (definition51MergeConfiguration lambda selected
            (boundary.retainedChart input)) ∂volume) =
        ∫ tail : Boltzmann.Configuration d k,
          density (boundary.ambient input tail) ∂volume := by
      calc
        _ = ∫ selected : Definition51PartialConfiguration d lambda,
            density (boundary.ambient input (boundary.tailChart selected))
              ∂volume := by
          apply integral_congr_ae
          filter_upwards with selected
          rw [boundary.merge_eq_ambient selected input]
        _ = _ := boundary.tailChart_measurePreserving.integral_comp'
          (fun tail ↦ density (boundary.ambient input tail))
    rw [← flowedTailTransport, ← densityTailTransport]
    simpa only [flowed, flowMap, flowMap_eq] using selectedEq

  let complementFlowInput : Boltzmann.Configuration d
        representative.1.data.incidence.lineCount →
      Boltzmann.Configuration d k → ℝ :=
    fun input tail ↦ flowed (boundary.ambient input tail)

  have sourceIntegral_eq_iteratedChartedComplementFlow :
      definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources (paperConfigurationToConfiguration z) n
          (classFirst.penroseBlock n) (classFirst.factorization n)
          (classFirst.localOrbit definition511Class k supported
            |>.representative.1) placement =
        ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
          ∫ tail : Boltzmann.Configuration d k,
            charted (fun input ↦ complementFlowInput input tail)
              (outputConfiguration nonroot) ∂volume ∂volume := by
    rw [sourceIntegral_eq_factorizedProduct]
    apply integral_congr_ae
    filter_upwards with nonroot
    apply integral_congr_ae
    filter_upwards with tail
    calc
      factorizedOnProduct (nonroot, tail) =
          (classFirst.penroseBlock n retained.1) flowed
            (boundary.ambient (outputConfiguration nonroot) tail) := by
        change (classFirst.penroseBlock n retained.1)
            (localFactorization.supportedDiscardedBlockOperator density)
            (boundary.ambient (outputConfiguration nonroot) tail) = _
        rw [← boundary.fullFlow.equation56]
        rfl
      _ = charted (fun input ↦ complementFlowInput input tail)
          (outputConfiguration nonroot) := by
        exact boundary.retainedLift flowed (outputConfiguration nonroot) tail

  have complementFlowTailIntegral_eq_unflowed : ∀ input :
      Boltzmann.Configuration d
        representative.1.data.incidence.lineCount,
      (∫ tail : Boltzmann.Configuration d k,
          complementFlowInput input tail ∂volume) =
        ∫ tail : Boltzmann.Configuration d k,
          definition48TruncatedSignedSectorDensity
            (data.sector
              (representative.1.data.incidence.lineCount + k))
            (data.initial
              (representative.1.data.incidence.lineCount + k))
            (definition48PreviousLayerOfFin i)
            (Boltzmann.Statistical.appendConfiguration input tail) ∂volume := by
    intro input
    calc
      _ = ∫ tail : Boltzmann.Configuration d k,
          density (boundary.ambient input tail) ∂volume := fixedRetainedL1 input
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with tail
        exact boundary.density_coherence input tail

  let decomposition :
      Definition539PhysicalPaperRootRegularIntegratedFlowDecompositionBoundary
        classFirst realization definition511Class k supported
          sourcePermutation complementFlowInput :=
    { truncated_eq := boundary.truncated_eq
      supportInjective := boundary.supportInjective
      sourceIntegral_eq_iteratedChartedComplementFlow :=
        sourceIntegral_eq_iteratedChartedComplementFlow
      complementFlowTailIntegral_eq_unflowed :=
        complementFlowTailIntegral_eq_unflowed }
  exact decomposition.toIntegratedSupportedPlacementBoundary

end Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary

end

end Boltzmann.HardSphere
