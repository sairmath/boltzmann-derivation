module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootActualErrorCanonicalJointL1

/-!
# Full-tail actual-error normalization transport

This module isolates the exact termwise residual which turns the canonical
normalized full-tail `L1` theorem into integrability of one arbitrary honest
actual-error placement.  The supplied permutation acts on the complete tail
carrier

`Fin (|M|ₚ - s + k)`.

It is not selected from a cardinality equality.  Its measurable action is
the existing `relabelConfiguration` equivalence, which preserves the exact
finite product phase volume automatically.  The paper root configuration is
appended unchanged, so this is a root-fixed ambient coordinate change.

The residual explicitly records normalized-subset transport and a
Definition-3.3 molecule isomorphism from the arbitrary placement to the
canonical relabeled placement.  The latter already preserves every root
label; its additional tail-label field says pointwise that the supplied tail
permutation gives the physical nonroot alignment.  Literal
almost-everywhere covariance is required for the actual source term itself.

This module does not construct the residual, infer operator or density
covariance from the present algebraic `Module.End` interface, convert an
aggregate equality into a termwise equality, use signed cancellation, or
assert any statement uniform over or summed across infinitely many `k`.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Exact full-tail normalization residual -/

/-- Exact physical and analytic residual for transporting the canonical
normalized full-tail actual-error term to one arbitrary honest placement.

The Definition-3.3 isomorphism fixes root labels by its existing
`rootLabel_map` field.  `placement_tail_label_map` gives its complete
nonroot physical-label action in terms of the supplied tail permutation.
The covariance field is deliberately literal and termwise. -/
structure Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class)
    (placement : Definition537PhysicalErrorTailPlacementFiber subset) :
    Type where
  /-- The canonical placement-orbit representative used by the committed
  joint-`L1` endpoint. -/
  canonicalPermutation : NonrootLinePermutation
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).representative.1
  /-- Explicit non-cardinal permutation of the complete full-tail carrier.
  Since the paper root is kept outside this carrier, its measurable action
  is the required root-fixed ambient coordinate change. -/
  ambientTailPermutation : Equiv.Perm (Fin
    (definition537Definition511FErrorParticleCount definition511Class - s + k))
  /-- The arbitrary retained tail subset is carried exactly to the paper's
  normalized first block. -/
  subset_map_eq_normalized :
    subset.1.map ambientTailPermutation.toEmbedding =
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount definition511Class - s + k)
        definition511Class (by omega)).1
  /-- Definition-3.3 molecule alignment from the arbitrary honest
  placement to the selected canonical relabeled placement.  Its built-in
  root-label law is the exact root-fixed part of the physical alignment. -/
  placementIso : LabeledMoleculeIso
    (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
      placement).representative.1
    ((definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).relabeledRepresentative
        canonicalPermutation).1
  /-- On every nonroot physical label `s+1+j`, the placement isomorphism
  acts by the supplied complete-tail permutation `j ↦ σ(j)`. -/
  placement_tail_label_map :
    ∀ (line : (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
        placement).representative.1.data.incidence.Line)
      (tail : Fin
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)),
      (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
          placement).representative.1.labels line = s + 1 + tail.1 →
        ((definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).relabeledRepresentative
              canonicalPermutation).1.labels
            (placementIso.dataIso.incidenceIso.lineEquiv line) =
          s + 1 + (ambientTailPermutation tail).1
  /-- Literal termwise covariance on the exact full-tail carrier, oriented
  so that the arbitrary term is pulled back to canonical coordinates. -/
  sourceTerm_ae_covariant :
    (fun fullTail : Boltzmann.Configuration d
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k) ↦
      definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources (paperConfigurationToConfiguration z)
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)
        ⟨definition511Class, subset, placement⟩
        (Boltzmann.Statistical.relabelConfiguration
          ambientTailPermutation fullTail)) =ᵐ[volume]
    (fun fullTail : Boltzmann.Configuration d
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k) ↦
      definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources (paperConfigurationToConfiguration z)
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)
        ⟨definition511Class,
          definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            definition511Class (by omega),
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).permutationToFiber
              canonicalPermutation⟩
        fullTail)

namespace Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary

/-- The canonical joint-`L1` endpoint and one exact root-fixed termwise
normalization residual imply integrability of the literal arbitrary-placement
full-tail source term. -/
theorem arbitraryPlacement_fullTail_integrable_of_canonicalJointL1
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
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
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class)
    (placement : Definition537PhysicalErrorTailPlacementFiber subset)
    (residual :
      Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary
        data i family sources z definition511Class support k subset placement)
    (jointMeasurable : AEStronglyMeasurable
      (fun parts : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s) ×
          Boltzmann.Configuration d k ↦
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          ⟨definition511Class,
            definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k)
              definition511Class (by omega),
            (definition538PhysicalActualErrorNormalizedAnchor
              definition511Class support k).permutationToFiber
                residual.canonicalPermutation⟩
          (Boltzmann.Statistical.appendConfiguration parts.1 parts.2))
      ((volume : Measure (Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s))).prod
        (volume : Measure (Boltzmann.Configuration d k))))
    (normMarginal_integrable : Integrable
      (fun head : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s) ↦
        ∫ tail : Boltzmann.Configuration d k,
          ‖definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources (paperConfigurationToConfiguration z)
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            ⟨definition511Class,
              definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
                (definition537Definition511FErrorParticleCount
                  definition511Class - s + k)
                definition511Class (by omega),
              (definition538PhysicalActualErrorNormalizedAnchor
                definition511Class support k).permutationToFiber
                  residual.canonicalPermutation⟩
            (Boltzmann.Statistical.appendConfiguration head tail)‖ ∂volume)
      volume) :
    Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          ⟨definition511Class, subset, placement⟩ fullTail)
      volume := by
  have canonicalIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          ⟨definition511Class,
            definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k)
              definition511Class (by omega),
            (definition538PhysicalActualErrorNormalizedAnchor
              definition511Class support k).permutationToFiber
                residual.canonicalPermutation⟩
          fullTail) volume :=
    definition538PhysicalActualErrorCanonicalPlacement_fullTail_integrable_of_jointMeasurable_normMarginal
      assembly z definition511Class support k residual.canonicalPermutation
        jointMeasurable normMarginal_integrable
  have pulledBackIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          ⟨definition511Class, subset, placement⟩
          (Boltzmann.Statistical.relabelConfiguration
            residual.ambientTailPermutation fullTail)) volume :=
    canonicalIntegrable.congr residual.sourceTerm_ae_covariant.symm
  have relabelEmbedding : MeasurableEmbedding
      (Boltzmann.Statistical.relabelConfiguration
        (d := d) residual.ambientTailPermutation) := by
    let relabelEquiv :=
      Boltzmann.Statistical.configurationRelabelMeasurableEquiv
        (d := d) residual.ambientTailPermutation
    have function_eq :
        (relabelEquiv : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) →
          Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)) =
          Boltzmann.Statistical.relabelConfiguration
            residual.ambientTailPermutation := by
      funext fullTail
      exact
        Boltzmann.Statistical.configurationRelabelMeasurableEquiv_apply
          residual.ambientTailPermutation fullTail
    rw [← function_eq]
    exact relabelEquiv.measurableEmbedding
  exact
    ((Boltzmann.Statistical.measurePreserving_relabelConfiguration
      (d := d) residual.ambientTailPermutation).integrable_comp_emb
        relabelEmbedding).mp pulledBackIntegrable

end Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary

end

end Boltzmann.HardSphere
