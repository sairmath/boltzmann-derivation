module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRegularCanonicalNormalizationTransportProvenance
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalFixedRootNonrootFubini

/-!
# Local reduction of the supported regular placement bridge

The support-aware paper-root equation-(5.39) bridge currently retains one
monolithic equality between a supported factorized full-tail source integral
and the corresponding canonical Remark-5.13 nonroot physical integral.  This
module reduces that equality to exactly two local residuals:

* pointwise coherence between the supported factorized source integrand and
  the canonical-charted fixed-`k` Penrose integrand after the exact full-tail
  split; and
* commutation of that algebraic charted Penrose operator with the fixed-`k`
  tail integral.

The existing class-first integration boundary supplies genuine integrability
of the source term.  Existing fixed-root head--tail Fubini, the physically
normalized nonroot chart, and its exact product-volume preservation discharge
all remaining coordinate and measure transport.  The final tail marginal is
definitionally the literal unweighted equation-(5.39) orbit value.

This module does not construct a retained-lift identification between the
source `penroseBlock` and the carrier-exact Penrose family, and it does not
derive integral commutation for an arbitrary algebraic linear map.  It also
uses no finite-cardinality equivalence, orbit constancy, or aggregate
cancellation.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem regularOrbit_particleCount_eq_lineCount
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    definition537Definition511FParticleCount definition511Class =
      (definition539RegularOrbitExactRepresentative
        ⟨definition511Class, permutation⟩).1.data.incidence.lineCount := by
  let representative := definition539RegularOrbitExactRepresentative
    ⟨definition511Class, permutation⟩
  have class_eq : definition511FClass
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative =
      definition511Class := by
    calc
      definition511FClass
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          representative =
        definition511FClass
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class) := by
        apply (definition511FClass_eq_iff
          (parameters.definition57ParametersAt i) (i.1 + 1) s _ _).2
        change LabeledMoleculeEquivalent
          ((definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1.relabelByNonrootPermutation permutation)
          (definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1
        exact ⟨((definition511FRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1.relabelByNonrootPermutationIso
            permutation).symm⟩
      _ = definition511Class :=
        definition511FClass_chosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class
  calc
    definition537Definition511FParticleCount definition511Class =
        definition537Definition511FParticleCount
          (definition511FClass
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative) := congrArg
              definition537Definition511FParticleCount class_eq.symm
    _ = representative.1.data.incidence.particleLineNumber :=
      definition537Definition511FParticleCount_mk representative
    _ = representative.1.data.incidence.lineCount :=
      representative.1.data.incidence.particleLineNumber_eq_lineCount

private noncomputable def regularOrbitFixedKTailIntegrand
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ)
    (configuration : Boltzmann.Configuration d
      (definition539RegularOrbitExactRepresentative
        ⟨definition511Class, permutation⟩).1.data.incidence.lineCount)
    (tail : Boltzmann.Configuration d k) : ℝ :=
  let index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized := definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  definition57ChartedPenroseOperator penrose molecule
      (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
    (fun retainedConfiguration ↦
      definition48TruncatedSignedSectorDensity
        (data.sector (representative.1.data.incidence.lineCount + k))
        (data.initial (representative.1.data.incidence.lineCount + k))
        (definition48PreviousLayerOfFin i)
        (Boltzmann.Statistical.appendConfiguration retainedConfiguration tail))
    configuration

private noncomputable def regularOrbitFixedKTailMarginalValue
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ)
    (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
      (d := d) i definition511Class) : ℝ :=
  let index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized := definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  definition57ChartedPenroseOperator penrose molecule
      (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
    (fun configuration ↦
      definition48TruncatedSignedCorrelationTailIntegral data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k)
    (assembleMoleculeConfiguration
      (remark513PhysicalNormalizedLineLabeling representative.1 normalized)
      (remark513PaperConfigurationToMoleculeRoot representative.1 s
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
        z,
      nonroot))

private theorem regularOrbitFixedKTailMarginalValue_eq_unweighted
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ)
    (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
      (d := d) i definition511Class) :
    regularOrbitFixedKTailMarginalValue data i penrose definition511Class z
        permutation k nonroot =
      definition539RegularPostL1OrbitUnweightedTailValue data i penrose
        definition511Class z permutation k nonroot := by
  rfl

private theorem integrable_configuration_cast_iff
    {d N N' : ℕ} (carrier_eq : N = N')
    (integrand : Boltzmann.Configuration d N → ℝ) :
    Integrable integrand ↔
      Integrable (fun configuration : Boltzmann.Configuration d N' ↦
        integrand (carrier_eq.symm ▸ configuration)) := by
  subst N'
  rfl

private theorem integral_configuration_eq_cast_integral
    {d N N' : ℕ} (carrier_eq : N = N')
    (integrand : Boltzmann.Configuration d N → ℝ) :
    (∫ configuration : Boltzmann.Configuration d N,
      integrand configuration ∂volume) =
      ∫ configuration : Boltzmann.Configuration d N',
        integrand (carrier_eq.symm ▸ configuration) ∂volume := by
  subst N'
  rfl

private noncomputable def regularSupportedTargetPermutation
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

private noncomputable def regularSupportedSourcePlacement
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
          |>.representative.2)).representative.1) :=
  (classFirst.localOrbit definition511Class k supported).fullOrbit
    |>.permutationToRealizedPlacement sourcePermutation

/-- A strict reduction of one supported source placement to two local facts.

The first field is the source-operator/coherent-coordinate square before
integration.  The second is exactly the fixed-`k` tail-integral interchange
for the charted Penrose operator.  Fixed-root splitting, physical nonroot
coordinates, volume transport, and source integrability are not fields: they
are supplied by existing exact theorems. -/
structure Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
    (classFirst : Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ)
    (supported : Definition538PhysicalPaperRootRealizedRegularClassTailSupport
      sources definition511Class k)
    (sourcePermutation : NonrootLinePermutation
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        ((classFirst.localOrbit definition511Class k supported)
          |>.representative.2)).representative.1) : Prop where
  source_pointwise :
    let targetPermutation := regularSupportedTargetPermutation classFirst
      definition511Class k supported sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    let normalized := definition539RegularOrbitExactRepresentative_normalized
      ⟨definition511Class, targetPermutation⟩
    let tailCount_eq := congrArg (fun q : ℕ ↦ q - s + k)
      (regularOrbit_particleCount_eq_lineCount definition511Class
        targetPermutation)
    ∀ (head : Boltzmann.Configuration d
        (representative.1.data.incidence.lineCount - s))
      (tail : Boltzmann.Configuration d k),
      definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k)
          (classFirst.penroseBlock
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class + k))
          (classFirst.factorization
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class + k))
          (regularSupportedSourcePlacement classFirst definition511Class k
            supported sourcePermutation)
          (tailCount_eq.symm ▸
            Boltzmann.Statistical.appendConfiguration head tail) =
        regularOrbitFixedKTailIntegrand data i penrose definition511Class
          targetPermutation k
          (definition538PhysicalNormalizedFixedRootHeadAssembly
            representative.1 normalized
            (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              representative)
            z head)
          tail
  target_tailIntegral_interchange :
    let targetPermutation := regularSupportedTargetPermutation classFirst
      definition511Class k supported sourcePermutation
    let representative := definition539RegularOrbitExactRepresentative
      ⟨definition511Class, targetPermutation⟩
    let normalized := definition539RegularOrbitExactRepresentative_normalized
      ⟨definition511Class, targetPermutation⟩
    ∀ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
        (d := d) i definition511Class,
      (∫ tail : Boltzmann.Configuration d k,
        regularOrbitFixedKTailIntegrand data i penrose definition511Class
          targetPermutation k
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling
              representative.1 normalized)
            (remark513PaperConfigurationToMoleculeRoot representative.1 s
              (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
                (parameters.definition57ParametersAt i) (i.1 + 1) s
                representative)
              z,
            nonroot))
          tail ∂volume) =
        regularOrbitFixedKTailMarginalValue data i penrose definition511Class
          z targetPermutation k nonroot

namespace Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary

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
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    {supported : Definition538PhysicalPaperRootRealizedRegularClassTailSupport
      sources definition511Class k}
    {sourcePermutation : NonrootLinePermutation
      (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
        ((classFirst.localOrbit definition511Class k supported)
          |>.representative.2)).representative.1}

/-- The two local reduction fields imply the exact supported-placement
equality consumed by the paper-root support bridge. -/
theorem to_supportedPlacementFullTail_eq_nonrootPhysical
    (boundary :
      Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary
        classFirst penrose definition511Class k supported sourcePermutation) :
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
        definition539RegularPostL1OrbitUnweightedTailValue data i penrose
          definition511Class z
          (regularCanonicalNormalizationPermutationTransport
            (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
              ((classFirst.localOrbit definition511Class k supported)
                |>.representative.2)) sourcePermutation)
          k nonroot ∂volume := by
  let targetPermutation := regularSupportedTargetPermutation classFirst
    definition511Class k supported sourcePermutation
  let representative := definition539RegularOrbitExactRepresentative
    ⟨definition511Class, targetPermutation⟩
  let normalized := definition539RegularOrbitExactRepresentative_normalized
    ⟨definition511Class, targetPermutation⟩
  let rootLabels :=
    definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  let tailCount_eq := congrArg (fun q : ℕ ↦ q - s + k)
    (regularOrbit_particleCount_eq_lineCount definition511Class
      targetPermutation)
  let sourcePlacement := regularSupportedSourcePlacement classFirst
    definition511Class k supported sourcePermutation
  let sourceIntegrand : Boltzmann.Configuration d
      (definition538PhysicalPaperRootRegularNonrootCount
        definition511Class + k) → ℝ :=
    definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
      data i family sources (paperConfigurationToConfiguration z)
      (definition538PhysicalPaperRootRegularNonrootCount
        definition511Class + k)
      (classFirst.penroseBlock
        (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k))
      (classFirst.factorization
        (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k))
      sourcePlacement
  let castSourceIntegrand : Boltzmann.Configuration d
      ((representative.1.data.incidence.lineCount - s) + k) → ℝ :=
    fun fullTail ↦ sourceIntegrand (tailCount_eq.symm ▸ fullTail)
  have sourceIntegrable : Integrable sourceIntegrand := by
    exact
      (classFirst.integration
        (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k))
        |>.supportedFactorizedRetainedSourceTailTerm_integrable
          definition511Class
          (classFirst.localOrbit definition511Class k supported
            |>.representative.1)
          sourcePlacement
  have castSourceIntegrable : Integrable castSourceIntegrand :=
    (integrable_configuration_cast_iff tailCount_eq sourceIntegrand).mp
      sourceIntegrable
  have pointwise : ∀
      (head : Boltzmann.Configuration d
        (representative.1.data.incidence.lineCount - s))
      (tail : Boltzmann.Configuration d k),
      castSourceIntegrand
          (Boltzmann.Statistical.appendConfiguration head tail) =
        regularOrbitFixedKTailIntegrand data i penrose definition511Class
          targetPermutation k
          (definition538PhysicalNormalizedFixedRootHeadAssembly
            representative.1 normalized rootLabels z head)
          tail := by
    intro head tail
    exact boundary.source_pointwise head tail
  have fubini :=
    definition538_integral_configuration_eq_physicalNormalized_nonroot_tail_integral
      representative.1 normalized rootLabels z castSourceIntegrand
      (regularOrbitFixedKTailIntegrand data i penrose definition511Class
        targetPermutation k)
      castSourceIntegrable pointwise
  change (∫ fullTail, sourceIntegrand fullTail ∂volume) = _
  calc
    (∫ fullTail, sourceIntegrand fullTail ∂volume) =
        ∫ fullTail, castSourceIntegrand fullTail ∂volume :=
      integral_configuration_eq_cast_integral tailCount_eq sourceIntegrand
    _ = ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
        ∫ tail : Boltzmann.Configuration d k,
          regularOrbitFixedKTailIntegrand data i penrose definition511Class
            targetPermutation k
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling
                representative.1 normalized)
              (remark513PaperConfigurationToMoleculeRoot representative.1 s
                rootLabels z,
              nonroot))
            tail ∂volume ∂volume := fubini
    _ = ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class,
        regularOrbitFixedKTailMarginalValue data i penrose definition511Class
          z targetPermutation k nonroot ∂volume := by
      apply integral_congr_ae
      filter_upwards with nonroot
      exact boundary.target_tailIntegral_interchange nonroot
    _ = ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class,
        definition539RegularPostL1OrbitUnweightedTailValue data i penrose
          definition511Class z targetPermutation k nonroot ∂volume := by
      apply integral_congr_ae
      filter_upwards with nonroot
      exact regularOrbitFixedKTailMarginalValue_eq_unweighted data i penrose
        definition511Class z targetPermutation k nonroot

end Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary

end

end Boltzmann.HardSphere
