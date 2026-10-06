module

public import Boltzmann.HardSphere.Definition514SupportInjectiveFlowFactorization

/-!
# Component reduction indicators and inherited-input flow factorization

the support-injective flow factorization proves exact component-flow factorization for arbitrary local densities
under injectivity on their nonzero supports.  This file supplies the physical
form of those densities.  Each the component product-flow conjugacy local realization is packaged with its
literal component labeling and oracle-prescribed governing property as a
`CertifiedMoleculePrescribedDynamics`; a supplied component reduction
predicate then gives the exact Definition-3.8 molecule indicator.

Multiplying that indicator by the input-multiplier bridge's inherited component input multiplier and
taking the product over all components yields exactly the product of all local
indicators times the original molecule's outside-`Hprev` input tensor.  Under
the paper-facing hypothesis that each local flow is injective where its
molecule indicator is one, the support-injective flow factorization gives summability and a signed flow-operator
product without assuming finite complete fibers.

The component reduction predicates, support injectivity, semantic restriction
closure, and local well-definedness remain explicit.  The product of component
indicators is not identified here with an ambient molecule indicator or a
Penrose cumulant.  Thus this is a conditional physical-input factorization,
not equation (5.59), equation (5.60), or Proposition 5.16.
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
    (baseClosure : ∀ part,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) base
          (localContext part))

/-- Package the genuine local realization selected by the reduction-restriction closure/the component product-flow conjugacy as certified
molecule-prescribed dynamics for its literal component context. -/
def definition514ComponentCertifiedPrescribedFlow
    (part : Option (Definition514SingleRoot M Hprev)) :
    CertifiedMoleculePrescribedDynamics d
      (definition514ComponentPart M Hprev part).data epsilon
      (definition317MoleculePrescriptionPredicate (localContext part)) where
  dynamics :=
    { labels := componentLabels part
      governingProperty := moleculePrescribedGoverningProperty
        (localContext part) (componentLabels part)
      realization := definition514ComponentRealizationFamily M Hprev context
        ambientLabels ambientRealization componentLabels base localContext
          baseClosure part }
  prescribed := rfl

@[simp]
theorem definition514ComponentCertifiedPrescribedFlow_labels
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentCertifiedPrescribedFlow M Hprev context ambientLabels
      ambientRealization componentLabels base localContext baseClosure part).dynamics.labels =
      componentLabels part :=
  rfl

@[simp]
theorem definition514ComponentCertifiedPrescribedFlow_realization
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentCertifiedPrescribedFlow M Hprev context ambientLabels
      ambientRealization componentLabels base localContext baseClosure
        part).dynamics.realization =
      definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext baseClosure part :=
  rfl

@[simp]
theorem definition514ComponentCertifiedPrescribedFlow_flowMap
    (part : Option (Definition514SingleRoot M Hprev))
    (time : ℝ≥0)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    (definition514ComponentCertifiedPrescribedFlow M Hprev context ambientLabels
      ambientRealization componentLabels base localContext baseClosure part).flowMap
        time localZ =
      modifiedFlowMap
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext baseClosure part)
        time localZ :=
  rfl

/-- A zero-or-one molecule reduction indicator is nonzero exactly when it is
one. -/
theorem moleculeReductionIndicator_ne_zero_iff_eq_one
    {data : MoleculeData}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (z : Configuration d data.incidence.lineCount) :
    moleculeReductionIndicator flow reducesToM z ≠ 0 ↔
      moleculeReductionIndicator flow reducesToM z = 1 := by
  rcases moleculeReductionIndicator_mem_zero_one flow reducesToM z with
    hzero | hone
  · simp [hzero]
  · simp [hone]

/-- The exact local density: the actual component reduction indicator times
the inherited outside-`Hprev` input multiplier. -/
def definition514ComponentIndicatorInputDensity
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data)
    (factor : ℕ → PhasePoint d → ℝ)
    (part : Option (Definition514SingleRoot M Hprev))
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) : ℝ :=
  moleculeReductionIndicator
      (definition514ComponentCertifiedPrescribedFlow M Hprev context
        ambientLabels ambientRealization componentLabels base localContext
          baseClosure part)
      (reducesToComponent part) localZ *
    definition514InheritedComponentInputMultiplier M Hprev d part
      (componentLabels part) factor localZ

/-- The product of the exact component indicator-input densities is the
product of the local indicators times the literal original outside-`Hprev`
input tensor. -/
theorem definition514ComponentIndicatorInputDensity_product
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data)
    (factor : ℕ → PhasePoint d → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    (∏ part,
      definition514ComponentIndicatorInputDensity M Hprev context ambientLabels
        ambientRealization componentLabels base localContext baseClosure
          reducesToComponent factor part
          (definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) z)) =
      (∏ part,
        moleculeReductionIndicator
          (definition514ComponentCertifiedPrescribedFlow M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              baseClosure part)
          (reducesToComponent part)
          (definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) z)) *
        ∏ line : M.1.data.incidence.Line,
          if M.1.labels line ∈ Hprev then 1
          else factor (M.1.labels line) (z (ambientLabels line)) := by
  simp only [definition514ComponentIndicatorInputDensity,
    Finset.prod_mul_distrib]
  rw [definition514NormalizedInheritedInputProduct_eq_original]

/-- Injectivity on the indicator-one support implies injectivity on the
nonzero support of the component indicator-input density. -/
theorem definition514ComponentIndicatorInputDensity_supportInjective
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data)
    (factor : ℕ → PhasePoint d → ℝ)
    (time : ℝ≥0)
    (indicatorSupportInjective : ∀ part, Set.InjOn
      ((definition514ComponentCertifiedPrescribedFlow M Hprev context
        ambientLabels ambientRealization componentLabels base localContext
          baseClosure part).flowMap time)
      {localZ | moleculeReductionIndicator
        (definition514ComponentCertifiedPrescribedFlow M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            baseClosure part)
        (reducesToComponent part) localZ = 1})
    (part : Option (Definition514SingleRoot M Hprev)) :
    Set.InjOn
      (modifiedFlowMap
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext baseClosure part)
        time)
      {localZ | definition514ComponentIndicatorInputDensity M Hprev context
        ambientLabels ambientRealization componentLabels base localContext
          baseClosure reducesToComponent factor part localZ ≠ 0} := by
  intro first hfirst second hsecond heq
  apply indicatorSupportInjective part
  · apply (moleculeReductionIndicator_ne_zero_iff_eq_one _ _ _).mp
    exact left_ne_zero_of_mul hfirst
  · apply (moleculeReductionIndicator_ne_zero_iff_eq_one _ _ _).mp
    exact left_ne_zero_of_mul hsecond
  · exact heq

variable
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)

include hwellDefined

/-- The exact product of local reduction indicators times the original input
tensor is summable on every genuine ambient flow fiber under local
indicator-support injectivity. -/
theorem definition514ComponentIndicatorInputFlowFiberSummable
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data)
    (factor : ℕ → PhasePoint d → ℝ)
    (time : ℝ≥0)
    (indicatorSupportInjective : ∀ part, Set.InjOn
      ((definition514ComponentCertifiedPrescribedFlow M Hprev context
        ambientLabels ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part).flowMap time)
      {localZ | moleculeReductionIndicator
        (definition514ComponentCertifiedPrescribedFlow M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part)
        (reducesToComponent part) localZ = 1}) :
    ModifiedFlowFiberSummable ambientRealization time
      (fun input =>
        (∏ part,
          moleculeReductionIndicator
            (definition514ComponentCertifiedPrescribedFlow M Hprev context
              ambientLabels ambientRealization componentLabels base localContext
                (fun p => hclosure p base) part)
            (reducesToComponent part)
            (definition514ReadNormalizedComponentConfiguration M Hprev
              ambientLabels part (componentLabels part) input)) *
          ∏ line : M.1.data.incidence.Line,
            if M.1.labels line ∈ Hprev then 1
            else factor (M.1.labels line) (input (ambientLabels line))) := by
  have hproduct :=
    definition514AmbientProductDensityFlowFiberSummable_of_supportInjective
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext hclosure hwellDefined time
        (definition514ComponentIndicatorInputDensity M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            (fun p => hclosure p base) reducesToComponent factor)
        (definition514ComponentIndicatorInputDensity_supportInjective M Hprev
          context ambientLabels ambientRealization componentLabels base
            localContext (fun p => hclosure p base) reducesToComponent factor
              time indicatorSupportInjective)
  intro output
  refine (hproduct output).congr ?_
  intro input
  exact definition514ComponentIndicatorInputDensity_product M Hprev context
    ambientLabels ambientRealization componentLabels base localContext
      (fun p => hclosure p base) reducesToComponent factor input

/-- Under local indicator-support injectivity, the genuine ambient signed
flow operator on the product of component indicators and the original input
tensor is the product of the corresponding genuine component operators. -/
theorem definition514ComponentIndicatorInputFlowOperator_eq_prod
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data)
    (factor : ℕ → PhasePoint d → ℝ)
    (time : ℝ≥0)
    (indicatorSupportInjective : ∀ part, Set.InjOn
      ((definition514ComponentCertifiedPrescribedFlow M Hprev context
        ambientLabels ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part).flowMap time)
      {localZ | moleculeReductionIndicator
        (definition514ComponentCertifiedPrescribedFlow M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part)
        (reducesToComponent part) localZ = 1})
    (z : Configuration d M.1.data.incidence.lineCount) :
    modifiedFlowOperator ambientRealization time
        (fun input =>
          (∏ part,
            moleculeReductionIndicator
              (definition514ComponentCertifiedPrescribedFlow M Hprev context
                ambientLabels ambientRealization componentLabels base localContext
                  (fun p => hclosure p base) part)
              (reducesToComponent part)
              (definition514ReadNormalizedComponentConfiguration M Hprev
                ambientLabels part (componentLabels part) input)) *
            ∏ line : M.1.data.incidence.Line,
              if M.1.labels line ∈ Hprev then 1
              else factor (M.1.labels line) (input (ambientLabels line)))
        (definition514ComponentIndicatorInputFlowFiberSummable M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            hclosure hwellDefined reducesToComponent factor time
              indicatorSupportInjective) z =
      ∏ part,
        modifiedFlowOperator
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time
          (definition514ComponentIndicatorInputDensity M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              (fun p => hclosure p base) reducesToComponent factor part)
          (definition514FlowFiberDensitySummable_of_supportInjective
            (modifiedFlowMap
              (definition514ComponentRealizationFamily M Hprev context
                ambientLabels ambientRealization componentLabels base
                  localContext (fun p => hclosure p base) part) time)
            (definition514ComponentIndicatorInputDensity M Hprev context
              ambientLabels ambientRealization componentLabels base localContext
                (fun p => hclosure p base) reducesToComponent factor part)
            (definition514ComponentIndicatorInputDensity_supportInjective M Hprev
              context ambientLabels ambientRealization componentLabels base
                localContext (fun p => hclosure p base) reducesToComponent
                  factor time indicatorSupportInjective part))
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part) := by
  have hproduct :=
    definition514AmbientProductFlowOperator_eq_prod_of_supportInjective M Hprev
      context ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined time
        (definition514ComponentIndicatorInputDensity M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            (fun p => hclosure p base) reducesToComponent factor)
        (definition514ComponentIndicatorInputDensity_supportInjective M Hprev
          context ambientLabels ambientRealization componentLabels base
            localContext (fun p => hclosure p base) reducesToComponent factor
              time indicatorSupportInjective) z
  simpa only [definition514ComponentIndicatorInputDensity_product] using hproduct

end

end Boltzmann.HardSphere
