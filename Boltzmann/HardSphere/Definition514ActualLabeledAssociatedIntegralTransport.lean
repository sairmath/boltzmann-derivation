module

public import Boltzmann.HardSphere.Definition514ComponentProductMeasure
public import Boltzmann.HardSphere.Definition514LabeledAssociatedTransportFactorization

/-!
# Fixed-root integration of the actual labeled associated transport

The pointwise actual-flow factorization from the labeled associated-transport factorization is transported through
the component product-measure module's measure-preserving decomposition of the nonroot configuration carrier.
The resulting theorem is an exact real-integral identity between the original
fixed-root ambient slice and its expression on the residual/single-component
product carrier.

The component factors are still evaluated at the component configurations
obtained from the assembled ambient configuration.  Consequently this does
not yet separate the right-hand side into a product of component integrals.
That remaining locality/Fubini step is essential in equation (5.60), so neither
(5.60) nor Proposition 5.16 is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
  MeasureTheory Classical
open scoped NNReal BigOperators ENNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (context : CMoleculePrescriptionContext d M.1.data epsilon layerWidth.1)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (ambientRealization : ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty context ambientLabels))
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : (part : Option (Definition514SingleRoot M Hprev)) →
      CMoleculePrescriptionContext d
        (definition514ComponentPart M Hprev part).data epsilon layerWidth.1)
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)
    (factor : ℕ → PhasePoint d → ℝ)
    (localSummable : Definition514LabeledAssociatedComponentTransportSummable
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure factor)

/-- On the component product-measure module's genuine component nonroot carrier, the ambient associated
transport is exactly the labeled associated-transport factorization's product of genuine component transports. -/
theorem definition514LabeledAssociatedTransport_at_componentNonrootCoordinates
    (root : MoleculeRootConfiguration d M.1.data)
    (componentNonroots :
      MoleculeNonrootConfiguration d
          (canonicalComponentRestrictionLabeledMolecule M.1
            (definition514CanonicalResidualComponents M.1 Hprev)).data ×
        (∀ index : Definition514SingleRoot M Hprev,
          MoleculeNonrootConfiguration d
            (canonicalComponentRestrictionLabeledMolecule M.1
              {definition57ExactComponentOfLine M.1 index.1}).data)) :
    let e := definition514ComponentNonrootConfigurationMeasurableEquiv
      M Hprev d
    associatedTransportOperator
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
          epsilon layerWidth ambientLabels)
        layerWidth
        (definition514AmbientInheritedInputTensor M Hprev ambientLabels factor)
        (definition514LabeledAssociatedAmbientTransportSummable M Hprev
          layerWidth context ambientLabels ambientRealization componentLabels
            base localContext hclosure hwellDefined factor localSummable)
        (assembleMoleculeConfiguration ambientLabels (root, e componentNonroots)) =
      ∏ part,
        associatedTransportOperator
          (definition514ComponentCertifiedPrescribedFlow M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part)
          (reducesByLabeledAssociatedTopologicalReductionCertificate d
            (definition514ComponentPart M Hprev part).data epsilon layerWidth
              (componentLabels part))
          layerWidth
          (definition514InheritedComponentInputMultiplier M Hprev d part
            (componentLabels part) factor)
          (localSummable part)
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels
            (assembleMoleculeConfiguration ambientLabels
              (root, e componentNonroots)) part) := by
  dsimp only
  exact definition514LabeledAssociatedTransport_eq_prod M Hprev layerWidth
    context ambientLabels ambientRealization componentLabels base localContext
      hclosure hwellDefined factor localSummable _

/-- Exact fixed-root real-integral change of variables for the actual labeled
associated transport.  Integrability is transferred as an equivalence, not
assumed independently on the two coordinate systems. -/
theorem definition514LabeledAssociatedTransport_fixedRoot_componentIntegral
    (root : MoleculeRootConfiguration d M.1.data) :
    let e := definition514ComponentNonrootConfigurationMeasurableEquiv
      M Hprev d
    let μ :=
      (volume : Measure (MoleculeNonrootConfiguration d
        (canonicalComponentRestrictionLabeledMolecule M.1
          (definition514CanonicalResidualComponents M.1 Hprev)).data)).prod
      (volume : Measure (∀ index : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d
          (canonicalComponentRestrictionLabeledMolecule M.1
            {definition57ExactComponentOfLine M.1 index.1}).data))
    let ambientOperator := fun z =>
      associatedTransportOperator
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
          epsilon layerWidth ambientLabels)
        layerWidth
        (definition514AmbientInheritedInputTensor M Hprev ambientLabels factor)
        (definition514LabeledAssociatedAmbientTransportSummable M Hprev
          layerWidth context ambientLabels ambientRealization componentLabels
            base localContext hclosure hwellDefined factor localSummable) z
    let componentProduct := fun componentNonroots =>
      ∏ part,
        associatedTransportOperator
          (definition514ComponentCertifiedPrescribedFlow M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part)
          (reducesByLabeledAssociatedTopologicalReductionCertificate d
            (definition514ComponentPart M Hprev part).data epsilon layerWidth
              (componentLabels part))
          layerWidth
          (definition514InheritedComponentInputMultiplier M Hprev d part
            (componentLabels part) factor)
          (localSummable part)
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels
            (assembleMoleculeConfiguration ambientLabels
              (root, e componentNonroots)) part)
    (Integrable componentProduct μ ↔
      Integrable (fun nonroots => ambientOperator
        (assembleMoleculeConfiguration ambientLabels (root, nonroots)))) ∧
    (∫ componentNonroots, componentProduct componentNonroots ∂μ) =
      ∫ nonroots, ambientOperator
        (assembleMoleculeConfiguration ambientLabels (root, nonroots)) := by
  dsimp only
  have hchange := definition514_component_fixedRoot_integrals M Hprev d
    ambientLabels root
    (fun z =>
      associatedTransportOperator
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
          epsilon layerWidth ambientLabels)
        layerWidth
        (definition514AmbientInheritedInputTensor M Hprev ambientLabels factor)
        (definition514LabeledAssociatedAmbientTransportSummable M Hprev
          layerWidth context ambientLabels ambientRealization componentLabels
            base localContext hclosure hwellDefined factor localSummable) z)
    (fun _ => 0)
  rcases hchange with ⟨hintegrable, hintegral, _⟩
  have hpoint :
      (fun componentNonroots =>
        associatedTransportOperator
          (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
            ambientRealization)
          (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
            epsilon layerWidth ambientLabels)
          layerWidth
          (definition514AmbientInheritedInputTensor M Hprev ambientLabels factor)
          (definition514LabeledAssociatedAmbientTransportSummable M Hprev
            layerWidth context ambientLabels ambientRealization componentLabels
              base localContext hclosure hwellDefined factor localSummable)
          (assembleMoleculeConfiguration ambientLabels
            (root, definition514ComponentNonrootConfigurationMeasurableEquiv
              M Hprev d componentNonroots))) =
        (fun componentNonroots =>
          ∏ part,
            associatedTransportOperator
              (definition514ComponentCertifiedPrescribedFlow M Hprev context
                ambientLabels ambientRealization componentLabels base localContext
                  (fun p => hclosure p base) part)
              (reducesByLabeledAssociatedTopologicalReductionCertificate d
                (definition514ComponentPart M Hprev part).data epsilon layerWidth
                  (componentLabels part))
              layerWidth
              (definition514InheritedComponentInputMultiplier M Hprev d part
                (componentLabels part) factor)
              (localSummable part)
              (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
                componentLabels
                (assembleMoleculeConfiguration ambientLabels
                  (root, definition514ComponentNonrootConfigurationMeasurableEquiv
                    M Hprev d componentNonroots)) part)) := by
    funext componentNonroots
    exact definition514LabeledAssociatedTransport_at_componentNonrootCoordinates
      M Hprev layerWidth context ambientLabels ambientRealization componentLabels
        base localContext hclosure hwellDefined factor localSummable root
          componentNonroots
  rw [hpoint] at hintegrable hintegral
  exact ⟨hintegrable, hintegral⟩

end

end Boltzmann.HardSphere
