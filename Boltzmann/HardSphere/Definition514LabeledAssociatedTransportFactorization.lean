module

public import Boltzmann.HardSphere.Definition514IntegrandFactorization
public import Boltzmann.HardSphere.Definition514ActualLabeledAssociatedFlowFactorization

/-!
# Labeled associated-transport factorization for Definition 5.14

The preceding actual-flow factorization is lifted here to the signed operator
from equation (3.10).  The common ambient transport time is identified with
every literal component transport time, and the ambient overlap parity is
proved to be the product of the component parities.  Thus both the unsigned
flow sum and the signed associated operator factor on the genuine prescribed
component flows for the inherited outside-`Hprev` input tensor.

This is a pointwise factorization for one factorized input and one fixed
family of compatible prescribed realizations.  Equation (5.59), in contrast,
is an equality of Penrose operator compositions on arbitrary inputs, and
equation (5.60) also integrates the resulting expressions.  Neither equation
nor Proposition 5.16 is claimed here.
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

/-- The ambient overlap parity is exactly the finite product of the residual
and all single-component overlap parities. -/
theorem definition514_overlapAtomSign_eq_componentParts_prod :
    overlapAtomSign M.1.data =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        overlapAtomSign (definition514ComponentPart M Hprev part).data := by
  rw [Fintype.prod_option]
  simpa [definition514ComponentPart] using
    definition514_overlapAtomSign_eq_residual_mul_single M Hprev

variable {d : ℕ} {epsilon : ℝ}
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

/-- The literal outside-`Hprev` tensor on the normalized ambient carrier. -/
def definition514AmbientInheritedInputTensor
    (factor : ℕ → PhasePoint d → ℝ) :
    Configuration d M.1.data.incidence.lineCount → ℝ :=
  fun input =>
    ∏ line : M.1.data.incidence.Line,
      if M.1.labels line ∈ Hprev then 1
      else factor (M.1.labels line) (input (ambientLabels line))

/-- Exact analytic premise on the genuine component associated transports.
Each component uses its own literal associated duration. -/
def Definition514LabeledAssociatedComponentTransportSummable
    (factor : ℕ → PhasePoint d → ℝ) : Prop :=
  ∀ part : Option (Definition514SingleRoot M Hprev),
    AssociatedTransportSummable
      (definition514ComponentCertifiedPrescribedFlow M Hprev context
        ambientLabels ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part)
      (reducesByLabeledAssociatedTopologicalReductionCertificate d
        (definition514ComponentPart M Hprev part).data epsilon layerWidth
          (componentLabels part))
      layerWidth
      (definition514InheritedComponentInputMultiplier M Hprev d part
        (componentLabels part) factor)

private theorem modifiedFlowOperator_eq_of_time_eq_of_fun_eq
    {N : ℕ} {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    {firstTime secondTime : ℝ≥0}
    {firstDensity secondDensity : Configuration d N → ℝ}
    (time_eq : firstTime = secondTime)
    (density_eq : firstDensity = secondDensity)
    (firstSummable : ModifiedFlowFiberSummable realization firstTime
      firstDensity)
    (secondSummable : ModifiedFlowFiberSummable realization secondTime
      secondDensity)
    (z : Configuration d N) :
    modifiedFlowOperator realization firstTime firstDensity firstSummable z =
      modifiedFlowOperator realization secondTime secondDensity
        secondSummable z := by
  subst secondTime
  subst secondDensity
  rfl

/-- Component associated-transport summability, after the proved equality of
component and ambient durations, supplies the actual labeled associated-flow factorization's common-time premise. -/
theorem definition514LabeledAssociatedComponentIndicatorInputSummable_at_ambientTime
    (factor : ℕ → PhasePoint d → ℝ)
    (localSummable : Definition514LabeledAssociatedComponentTransportSummable
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure factor) :
    Definition514ComponentIndicatorInputFlowFiberSummable M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure
        (fun part =>
          reducesByLabeledAssociatedTopologicalReductionCertificate d
            (definition514ComponentPart M Hprev part).data epsilon layerWidth
              (componentLabels part))
        factor (associatedTransportTime M.1.data layerWidth.1) := by
  unfold Definition514ComponentIndicatorInputFlowFiberSummable
  intro part output
  rw [definition514Ambient_component_associatedTransportTime_eq M Hprev
    layerWidth.1 part]
  refine (localSummable part output).congr ?_
  intro input
  rfl

include hwellDefined

/-- The ambient label-compatible associated transport is summable for the
literal inherited tensor whenever every genuine component transport is. -/
theorem definition514LabeledAssociatedAmbientTransportSummable
    (factor : ℕ → PhasePoint d → ℝ)
    (localSummable : Definition514LabeledAssociatedComponentTransportSummable
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure factor) :
    AssociatedTransportSummable
      (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
        ambientRealization)
      (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
        epsilon layerWidth ambientLabels)
      layerWidth
      (definition514AmbientInheritedInputTensor M Hprev ambientLabels factor) := by
  have hsummable :=
    definition514LabeledAssociatedAmbientIndicatorInputFlowFiberSummable_of_componentSummable
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure hwellDefined factor
        (associatedTransportTime M.1.data layerWidth.1)
        (definition514LabeledAssociatedComponentIndicatorInputSummable_at_ambientTime
          M Hprev layerWidth context ambientLabels ambientRealization
            componentLabels base localContext hclosure factor
              localSummable)
  unfold AssociatedTransportSummable
  intro output
  refine (hsummable output).congr ?_
  intro input
  rfl

/-- The unsigned associated flow sum for the inherited ambient input is the
product of the genuine component unsigned associated flow sums. -/
theorem definition514LabeledAssociatedAbsoluteTransport_eq_prod
    (factor : ℕ → PhasePoint d → ℝ)
    (localSummable : Definition514LabeledAssociatedComponentTransportSummable
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure factor)
    (z : Configuration d M.1.data.incidence.lineCount) :
    absoluteAssociatedTransportOperator
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
          epsilon layerWidth ambientLabels)
        layerWidth
        (definition514AmbientInheritedInputTensor M Hprev ambientLabels factor)
        (definition514LabeledAssociatedAmbientTransportSummable M Hprev
          layerWidth context ambientLabels ambientRealization componentLabels
            base localContext hclosure hwellDefined factor localSummable) z =
      ∏ part,
        absoluteAssociatedTransportOperator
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
            componentLabels z part) := by
  have hraw :=
    definition514LabeledAssociatedAmbientIndicatorInputFlowOperator_eq_prod_of_componentSummable
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure hwellDefined factor
        (associatedTransportTime M.1.data layerWidth.1)
        (definition514LabeledAssociatedComponentIndicatorInputSummable_at_ambientTime
          M Hprev layerWidth context ambientLabels ambientRealization
            componentLabels base localContext hclosure factor
              localSummable) z
  calc
    absoluteAssociatedTransportOperator
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
          epsilon layerWidth ambientLabels)
        layerWidth
        (definition514AmbientInheritedInputTensor M Hprev ambientLabels factor)
        (definition514LabeledAssociatedAmbientTransportSummable M Hprev
          layerWidth context ambientLabels ambientRealization componentLabels
            base localContext hclosure hwellDefined factor localSummable) z =
      modifiedFlowOperator ambientRealization
        (associatedTransportTime M.1.data layerWidth.1)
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
            componentLabels base localContext hclosure hwellDefined factor
              (associatedTransportTime M.1.data layerWidth.1)
              (definition514LabeledAssociatedComponentIndicatorInputSummable_at_ambientTime
                M Hprev layerWidth context ambientLabels ambientRealization
                  componentLabels base localContext hclosure factor
                    localSummable)) z := by
          rfl
    _ = ∏ part,
        modifiedFlowOperator
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part)
          (associatedTransportTime M.1.data layerWidth.1)
          (definition514ComponentIndicatorInputDensity M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              (fun p => hclosure p base)
              (fun currentPart =>
                reducesByLabeledAssociatedTopologicalReductionCertificate d
                  (definition514ComponentPart M Hprev currentPart).data epsilon
                    layerWidth (componentLabels currentPart))
              factor part)
          ((definition514LabeledAssociatedComponentIndicatorInputSummable_at_ambientTime
            M Hprev layerWidth context ambientLabels ambientRealization
              componentLabels base localContext hclosure factor
                localSummable) part)
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part) := hraw
    _ = ∏ part,
        absoluteAssociatedTransportOperator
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
            componentLabels z part) := by
      apply Finset.prod_congr rfl
      intro part _
      unfold absoluteAssociatedTransportOperator
      exact modifiedFlowOperator_eq_of_time_eq_of_fun_eq
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part)
        (definition514Ambient_component_associatedTransportTime_eq M Hprev
          layerWidth.1 part)
        (by
          funext input
          rfl)
        ((definition514LabeledAssociatedComponentIndicatorInputSummable_at_ambientTime
          M Hprev layerWidth context ambientLabels ambientRealization
            componentLabels base localContext hclosure factor
              localSummable) part)
        (localSummable part)
        (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels z part)

/-- The signed equation-(3.10) associated operator factors with the same
genuine component flows and the exact product of overlap parity signs. -/
theorem definition514LabeledAssociatedTransport_eq_prod
    (factor : ℕ → PhasePoint d → ℝ)
    (localSummable : Definition514LabeledAssociatedComponentTransportSummable
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure factor)
    (z : Configuration d M.1.data.incidence.lineCount) :
    associatedTransportOperator
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
          epsilon layerWidth ambientLabels)
        layerWidth
        (definition514AmbientInheritedInputTensor M Hprev ambientLabels factor)
        (definition514LabeledAssociatedAmbientTransportSummable M Hprev
          layerWidth context ambientLabels ambientRealization componentLabels
            base localContext hclosure hwellDefined factor localSummable) z =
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
            componentLabels z part) := by
  unfold associatedTransportOperator
  rw [definition514LabeledAssociatedAbsoluteTransport_eq_prod M Hprev
    layerWidth context ambientLabels ambientRealization componentLabels base
      localContext hclosure hwellDefined factor localSummable z]
  rw [definition514_overlapAtomSign_eq_componentParts_prod M Hprev]
  rw [Finset.prod_mul_distrib]

end

end Boltzmann.HardSphere
