module

public import Boltzmann.HardSphere.Definition514SummableFlowFactorization

/-!
# Ambient indicator-input factorization from local summability

the ambient reduction-indicator factorization reaches the genuine ambient molecule indicator and inherited input tensor
but uses support injectivity to justify the signed flow-fiber sums.  the summable flow factorization shows
that this extra hypothesis is unnecessary once the genuine local
indicator-input densities are summable on their own flow fibers.

This file combines those two exact interfaces.  The ambient density is
pointwise identified with the product of the actual component densities using
the trajectory-level reduction-factorization proposition, and the summable flow factorization then gives
the true signed modified-flow-operator product formula.

The local flow-fiber summability, semantic restriction closure, pointwise
well-definedness, and trajectory-level reduction factorization remain
explicit.  Nothing here derives those hypotheses or proves equation (5.59),
equation (5.60), or Proposition 5.16.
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
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (ambientRealization : ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty context ambientLabels))
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : (part : Option (Definition514SingleRoot M Hprev)) →
      CMoleculePrescriptionContext d
        (definition514ComponentPart M Hprev part).data epsilon tau)
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)

include hwellDefined

/-- Genuine local indicator-input summability, stated on each actual component
flow rather than through a finite-fiber or support-injectivity surrogate. -/
def Definition514ComponentIndicatorInputFlowFiberSummable
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data)
    (factor : ℕ → PhasePoint d → ℝ)
    (time : ℝ≥0) : Prop :=
  ∀ part,
    ModifiedFlowFiberSummable
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part) time
      (definition514ComponentIndicatorInputDensity M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) reducesToComponent factor part)

/-- Coordinatewise summability of the genuine local indicator-input densities
implies summability of the exact ambient indicator-input density. -/
theorem definition514AmbientIndicatorInputFlowFiberSummable_of_componentSummable
    (reducesToAmbient : TopologicallyReducesToM d M.1.data)
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data)
    (hfactorizes : Definition514MoleculeReductionFactorizesOverComponents
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext (fun part => hclosure part base) reducesToAmbient
          reducesToComponent)
    (factor : ℕ → PhasePoint d → ℝ)
    (time : ℝ≥0)
    (localSummable : Definition514ComponentIndicatorInputFlowFiberSummable
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext hclosure reducesToComponent factor time) :
    ModifiedFlowFiberSummable ambientRealization time
      (fun input =>
        moleculeReductionIndicator
            (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
              ambientRealization)
            reducesToAmbient input *
          ∏ line : M.1.data.incidence.Line,
            if M.1.labels line ∈ Hprev then 1
            else factor (M.1.labels line) (input (ambientLabels line))) := by
  have hproduct :=
    definition514AmbientProductDensityFlowFiberSummable_of_componentSummable
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext hclosure hwellDefined time
        (definition514ComponentIndicatorInputDensity M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            (fun p => hclosure p base) reducesToComponent factor)
        (fun part localOutput => localSummable part localOutput)
  intro output
  refine (hproduct output).congr ?_
  intro input
  exact definition514ComponentIndicatorInputDensity_product_eq_ambient M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      (fun part => hclosure part base) reducesToAmbient reducesToComponent
        hfactorizes factor input.1

/-- Under genuine local flow-fiber summability, the true ambient signed flow
operator on the ambient molecule indicator and inherited input tensor is the
product of the true component signed operators. -/
theorem definition514AmbientIndicatorInputFlowOperator_eq_prod_of_componentSummable
    (reducesToAmbient : TopologicallyReducesToM d M.1.data)
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data)
    (hfactorizes : Definition514MoleculeReductionFactorizesOverComponents
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext (fun part => hclosure part base) reducesToAmbient
          reducesToComponent)
    (factor : ℕ → PhasePoint d → ℝ)
    (time : ℝ≥0)
    (localSummable : Definition514ComponentIndicatorInputFlowFiberSummable
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext hclosure reducesToComponent factor time)
    (z : Configuration d M.1.data.incidence.lineCount) :
    modifiedFlowOperator ambientRealization time
        (fun input =>
          moleculeReductionIndicator
              (definition514AmbientCertifiedPrescribedFlow M context
                ambientLabels ambientRealization)
              reducesToAmbient input *
            ∏ line : M.1.data.incidence.Line,
              if M.1.labels line ∈ Hprev then 1
              else factor (M.1.labels line) (input (ambientLabels line)))
        (definition514AmbientIndicatorInputFlowFiberSummable_of_componentSummable
          M Hprev context ambientLabels ambientRealization componentLabels base
            localContext hclosure hwellDefined reducesToAmbient
              reducesToComponent hfactorizes factor time localSummable) z =
      ∏ part,
        modifiedFlowOperator
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time
          (definition514ComponentIndicatorInputDensity M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              (fun p => hclosure p base) reducesToComponent factor part)
          (localSummable part)
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part) := by
  have hdensity :
      (fun input : Configuration d M.1.data.incidence.lineCount =>
        moleculeReductionIndicator
            (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
              ambientRealization)
            reducesToAmbient input *
          ∏ line : M.1.data.incidence.Line,
            if M.1.labels line ∈ Hprev then 1
            else factor (M.1.labels line) (input (ambientLabels line))) =
      (fun input : Configuration d M.1.data.incidence.lineCount =>
        ∏ part,
          definition514ComponentIndicatorInputDensity M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              (fun p => hclosure p base) reducesToComponent factor part
              (definition514ReadNormalizedComponentConfiguration M Hprev
                ambientLabels part (componentLabels part) input)) := by
    funext input
    symm
    exact definition514ComponentIndicatorInputDensity_product_eq_ambient M Hprev
      context ambientLabels ambientRealization componentLabels base localContext
        (fun part => hclosure part base) reducesToAmbient reducesToComponent
          hfactorizes factor input
  have hproduct :=
    definition514AmbientProductFlowOperator_eq_prod_of_componentSummable M Hprev
      context ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined time
        (definition514ComponentIndicatorInputDensity M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            (fun p => hclosure p base) reducesToComponent factor)
        (fun part localOutput => localSummable part localOutput) z
  have hleft :
      modifiedFlowOperator ambientRealization time
          (fun input =>
            moleculeReductionIndicator
                (definition514AmbientCertifiedPrescribedFlow M context
                  ambientLabels ambientRealization)
                reducesToAmbient input *
              ∏ line : M.1.data.incidence.Line,
                if M.1.labels line ∈ Hprev then 1
                else factor (M.1.labels line) (input (ambientLabels line)))
          (definition514AmbientIndicatorInputFlowFiberSummable_of_componentSummable
            M Hprev context ambientLabels ambientRealization componentLabels base
              localContext hclosure hwellDefined reducesToAmbient
                reducesToComponent hfactorizes factor time localSummable) z =
        modifiedFlowOperator ambientRealization time
          (fun input =>
            ∏ part,
              definition514ComponentIndicatorInputDensity M Hprev context
                ambientLabels ambientRealization componentLabels base localContext
                  (fun p => hclosure p base) reducesToComponent factor part
                  (definition514ReadNormalizedComponentConfiguration M Hprev
                    ambientLabels part (componentLabels part) input))
          (definition514AmbientProductDensityFlowFiberSummable_of_componentSummable
            M Hprev context ambientLabels ambientRealization componentLabels base
              localContext hclosure hwellDefined time
              (definition514ComponentIndicatorInputDensity M Hprev context
                ambientLabels ambientRealization componentLabels base localContext
                  (fun p => hclosure p base) reducesToComponent factor)
              (fun part localOutput => localSummable part localOutput)) z := by
    unfold modifiedFlowOperator
    exact tsum_congr fun input => congrFun hdensity input.1
  exact hleft.trans hproduct

end

end Boltzmann.HardSphere
