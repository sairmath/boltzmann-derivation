module

public import Boltzmann.HardSphere.Definition514AmbientSummableIndicatorFactorization
public import Boltzmann.HardSphere.Definition514ActualLabeledAssociatedIndicatorFactorization

/-!
# Actual labeled associated flow factorization for Definition 5.14

The actual labeled associated-indicator factorization derives the formerly
explicit trajectory-level reduction-factorization hypothesis from the
structural closure and well-definedness inputs. This file specializes the
existing exact density, flow-fiber summability, and signed flow-operator
interfaces to the resulting label-compatible associated-support
factorization.

Structural closure, well-definedness and local flow-fiber summability remain
explicit. The paper's equation (5.59) is a Penrose-operator composition
identity, while the statements below concern one fixed family of genuine
prescribed realizations and their zero-one support indicators. Accordingly no
equation-(5.59), equation-(5.60), or
Proposition-5.16 identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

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

include hwellDefined

/-- Product of the genuine component indicator-input densities, with the
label-compatible associated support, equals the ambient indicator times the
literal outside-`Hprev` input tensor. -/
theorem definition514LabeledAssociatedComponentIndicatorInputDensity_product_eq_ambient
    (factor : ℕ → PhasePoint d → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    (∏ part,
      definition514ComponentIndicatorInputDensity M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base)
          (fun currentPart =>
            reducesByLabeledAssociatedTopologicalReductionCertificate d
              (definition514ComponentPart M Hprev currentPart).data epsilon
                layerWidth (componentLabels currentPart))
          factor part
          (definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) z)) =
      moleculeReductionIndicator
          (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
            ambientRealization)
          (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
            epsilon layerWidth ambientLabels) z *
        ∏ line : M.1.data.incidence.Line,
          if M.1.labels line ∈ Hprev then 1
          else factor (M.1.labels line) (z (ambientLabels line)) :=
  definition514ComponentIndicatorInputDensity_product_eq_ambient M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      (fun part => hclosure part base)
      (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
        epsilon layerWidth ambientLabels)
      (fun part =>
        reducesByLabeledAssociatedTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth
            (componentLabels part))
      (definition514MoleculeLabeledAssociatedReductionFactorizesOverComponents
        M Hprev layerWidth context ambientLabels ambientRealization
          componentLabels base localContext hclosure hwellDefined)
      factor z

/-- Genuine local flow-fiber summability implies flow-fiber summability of
the exact ambient label-compatible associated indicator-input density. -/
theorem definition514LabeledAssociatedAmbientIndicatorInputFlowFiberSummable_of_componentSummable
    (factor : ℕ → PhasePoint d → ℝ)
    (time : ℝ≥0)
    (localSummable : Definition514ComponentIndicatorInputFlowFiberSummable
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext hclosure
        (fun part =>
          reducesByLabeledAssociatedTopologicalReductionCertificate d
            (definition514ComponentPart M Hprev part).data epsilon layerWidth
              (componentLabels part))
        factor time) :
    ModifiedFlowFiberSummable ambientRealization time
      (fun input =>
        moleculeReductionIndicator
            (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
              ambientRealization)
            (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
              epsilon layerWidth ambientLabels) input *
          ∏ line : M.1.data.incidence.Line,
            if M.1.labels line ∈ Hprev then 1
            else factor (M.1.labels line) (input (ambientLabels line))) :=
  definition514AmbientIndicatorInputFlowFiberSummable_of_componentSummable
    M Hprev context ambientLabels ambientRealization componentLabels base
      localContext hclosure hwellDefined
      (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
        epsilon layerWidth ambientLabels)
      (fun part =>
        reducesByLabeledAssociatedTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth
            (componentLabels part))
      (definition514MoleculeLabeledAssociatedReductionFactorizesOverComponents
        M Hprev layerWidth context ambientLabels ambientRealization
          componentLabels base localContext hclosure hwellDefined)
      factor time localSummable

/-- The genuine ambient signed flow operator on the label-compatible
associated indicator and inherited input tensor factors into the finite
product of the genuine component signed operators. -/
theorem definition514LabeledAssociatedAmbientIndicatorInputFlowOperator_eq_prod_of_componentSummable
    (factor : ℕ → PhasePoint d → ℝ)
    (time : ℝ≥0)
    (localSummable : Definition514ComponentIndicatorInputFlowFiberSummable
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext hclosure
        (fun part =>
          reducesByLabeledAssociatedTopologicalReductionCertificate d
            (definition514ComponentPart M Hprev part).data epsilon layerWidth
              (componentLabels part))
        factor time)
    (z : Configuration d M.1.data.incidence.lineCount) :
    modifiedFlowOperator ambientRealization time
        (fun input =>
          moleculeReductionIndicator
              (definition514AmbientCertifiedPrescribedFlow M context
                ambientLabels ambientRealization)
              (reducesByLabeledAssociatedTopologicalReductionCertificate d
                M.1.data epsilon layerWidth ambientLabels) input *
            ∏ line : M.1.data.incidence.Line,
              if M.1.labels line ∈ Hprev then 1
              else factor (M.1.labels line) (input (ambientLabels line)))
        (definition514LabeledAssociatedAmbientIndicatorInputFlowFiberSummable_of_componentSummable
          M Hprev layerWidth context ambientLabels ambientRealization
            componentLabels base localContext hclosure hwellDefined factor time
              localSummable) z =
      ∏ part,
        modifiedFlowOperator
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time
          (definition514ComponentIndicatorInputDensity M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              (fun p => hclosure p base)
              (fun currentPart =>
                reducesByLabeledAssociatedTopologicalReductionCertificate d
                  (definition514ComponentPart M Hprev currentPart).data epsilon
                    layerWidth (componentLabels currentPart))
              factor part)
          (localSummable part)
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part) :=
  definition514AmbientIndicatorInputFlowOperator_eq_prod_of_componentSummable
    M Hprev context ambientLabels ambientRealization componentLabels base
      localContext hclosure hwellDefined
      (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
        epsilon layerWidth ambientLabels)
      (fun part =>
        reducesByLabeledAssociatedTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth
            (componentLabels part))
      (definition514MoleculeLabeledAssociatedReductionFactorizesOverComponents
        M Hprev layerWidth context ambientLabels ambientRealization
          componentLabels base localContext hclosure hwellDefined)
      factor time localSummable z

end

end Boltzmann.HardSphere
