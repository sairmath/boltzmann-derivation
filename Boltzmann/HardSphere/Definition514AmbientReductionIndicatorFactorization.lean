module

public import Boltzmann.HardSphere.Definition514ComponentIndicatorInputFlowFactorization

/-!
# Ambient/component reduction-indicator factorization for Definition 5.14

the component-indicator flow factorization reaches the exact product of the genuine component molecule indicators
and the inherited input tensor.  This file isolates the remaining topological
statement at trajectory level.  The named compatibility proposition says that
the actual ambient prescribed trajectory reduces to the ambient molecule if
and only if every actual residual/single-component trajectory reduces to its
literal component molecule, after the explicit the component product-flow conjugacy configuration bridge.

From that semantic proposition, rather than from an assumed numerical
identity, the product of all zero-one component indicators is proved equal to
the ambient molecule indicator.  The equality is then propagated through the
input density, fiber summability, and the component-indicator flow factorization's genuine signed flow-operator
factorization.

The reduction-factorization proposition, semantic restriction closure, local
well-definedness, and support injectivity remain explicit.  In particular,
this file does not construct or split `TopologicalReduction` certificates and
does not prove equation (5.59), equation (5.60), or Proposition 5.16.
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

/-- Package the supplied ambient molecule-prescribed realization without
changing its labeling, governing property, trajectory, or carrier. -/
def definition514AmbientCertifiedPrescribedFlow :
    CertifiedMoleculePrescribedDynamics d M.1.data epsilon
      (definition317MoleculePrescriptionPredicate context) where
  dynamics :=
    { labels := ambientLabels
      governingProperty := moleculePrescribedGoverningProperty context ambientLabels
      realization := ambientRealization }
  prescribed := rfl

@[simp]
theorem definition514AmbientCertifiedPrescribedFlow_realization :
    (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
      ambientRealization).dynamics.realization = ambientRealization :=
  rfl

@[simp]
theorem definition514AmbientCertifiedPrescribedFlow_flowMap
    (time : ℝ≥0) (z : Configuration d M.1.data.incidence.lineCount) :
    (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
      ambientRealization).flowMap time z =
      modifiedFlowMap ambientRealization time z :=
  rfl

/-- Exact semantic compatibility still required at the Definition-5.14
split: the actual ambient reduction holds precisely when every actual
component reduction holds on the corresponding projected local trajectory.

This proposition is deliberately about reduction predicates on trajectories,
not an equality of real-valued indicators. -/
def Definition514MoleculeReductionFactorizesOverComponents
    (reducesToAmbient : TopologicallyReducesToM d M.1.data)
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data) : Prop :=
  ∀ z : Configuration d M.1.data.incidence.lineCount,
    reducesToAmbient
        ((definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization).trajectory z) ↔
      ∀ part,
        reducesToComponent part
          ((definition514ComponentCertifiedPrescribedFlow M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              baseClosure part).trajectory
            (definition514ReadNormalizedComponentConfiguration M Hprev
              ambientLabels part (componentLabels part) z))

/-- A trajectory-level ambient/component reduction equivalence forces the
finite product of the exact component zero-one indicators to be the exact
ambient zero-one indicator. -/
theorem definition514MoleculeReductionIndicator_product_eq_ambient
    (reducesToAmbient : TopologicallyReducesToM d M.1.data)
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data)
    (hfactorizes : Definition514MoleculeReductionFactorizesOverComponents
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext baseClosure reducesToAmbient reducesToComponent)
    (z : Configuration d M.1.data.incidence.lineCount) :
    (∏ part,
      moleculeReductionIndicator
        (definition514ComponentCertifiedPrescribedFlow M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            baseClosure part)
        (reducesToComponent part)
        (definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
          part (componentLabels part) z)) =
      moleculeReductionIndicator
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization)
        reducesToAmbient z := by
  classical
  by_cases hambient : reducesToAmbient
      ((definition514AmbientCertifiedPrescribedFlow M context ambientLabels
        ambientRealization).trajectory z)
  · have hparts := (hfactorizes z).mp hambient
    have hone : ∀ part,
        moleculeReductionIndicator
          (definition514ComponentCertifiedPrescribedFlow M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              baseClosure part)
          (reducesToComponent part)
          (definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) z) = 1 := by
      intro part
      exact moleculeReductionIndicator_eq_one_iff
        (definition514ComponentCertifiedPrescribedFlow M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            baseClosure part)
        (reducesToComponent part)
        (definition514ReadNormalizedComponentConfiguration M Hprev
          ambientLabels part (componentLabels part) z) |>.mpr (hparts part)
    have hambientIndicator :
        moleculeReductionIndicator
          (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
            ambientRealization)
          reducesToAmbient z = 1 :=
      (moleculeReductionIndicator_eq_one_iff
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization) reducesToAmbient z).mpr hambient
    calc
      (∏ part,
          moleculeReductionIndicator
            (definition514ComponentCertifiedPrescribedFlow M Hprev context
              ambientLabels ambientRealization componentLabels base localContext
                baseClosure part)
            (reducesToComponent part)
            (definition514ReadNormalizedComponentConfiguration M Hprev
              ambientLabels part (componentLabels part) z)) =
          ∏ _part : Option (Definition514SingleRoot M Hprev), (1 : ℝ) := by
            apply Finset.prod_congr rfl
            intro part _
            exact hone part
      _ = 1 := by simp
      _ = moleculeReductionIndicator
          (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
            ambientRealization)
          reducesToAmbient z := hambientIndicator.symm
  · have hnotParts : ¬ ∀ part,
        reducesToComponent part
          ((definition514ComponentCertifiedPrescribedFlow M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              baseClosure part).trajectory
            (definition514ReadNormalizedComponentConfiguration M Hprev
              ambientLabels part (componentLabels part) z)) := by
      intro hparts
      exact hambient ((hfactorizes z).mpr hparts)
    push Not at hnotParts
    obtain ⟨part, hpart⟩ := hnotParts
    have hzero :
        moleculeReductionIndicator
          (definition514ComponentCertifiedPrescribedFlow M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              baseClosure part)
          (reducesToComponent part)
          (definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) z) = 0 :=
      (moleculeReductionIndicator_eq_zero_iff
        (definition514ComponentCertifiedPrescribedFlow M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            baseClosure part)
        (reducesToComponent part)
        (definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
          part (componentLabels part) z)).mpr hpart
    have hambientIndicator :
        moleculeReductionIndicator
          (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
            ambientRealization)
          reducesToAmbient z = 0 :=
      (moleculeReductionIndicator_eq_zero_iff
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization) reducesToAmbient z).mpr hambient
    calc
      (∏ currentPart,
          moleculeReductionIndicator
            (definition514ComponentCertifiedPrescribedFlow M Hprev context
              ambientLabels ambientRealization componentLabels base localContext
                baseClosure currentPart)
            (reducesToComponent currentPart)
            (definition514ReadNormalizedComponentConfiguration M Hprev
              ambientLabels currentPart (componentLabels currentPart) z)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ part) hzero
      _ = moleculeReductionIndicator
          (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
            ambientRealization)
          reducesToAmbient z := hambientIndicator.symm

/-- The product of the genuine component indicator-input densities is the
ambient molecule indicator times the literal original outside-`Hprev` input
tensor. -/
theorem definition514ComponentIndicatorInputDensity_product_eq_ambient
    (reducesToAmbient : TopologicallyReducesToM d M.1.data)
    (reducesToComponent : (part : Option (Definition514SingleRoot M Hprev)) →
      TopologicallyReducesToM d
        (definition514ComponentPart M Hprev part).data)
    (hfactorizes : Definition514MoleculeReductionFactorizesOverComponents
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext baseClosure reducesToAmbient reducesToComponent)
    (factor : ℕ → PhasePoint d → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    (∏ part,
      definition514ComponentIndicatorInputDensity M Hprev context ambientLabels
        ambientRealization componentLabels base localContext baseClosure
          reducesToComponent factor part
          (definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) z)) =
      moleculeReductionIndicator
          (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
            ambientRealization)
          reducesToAmbient z *
        ∏ line : M.1.data.incidence.Line,
          if M.1.labels line ∈ Hprev then 1
          else factor (M.1.labels line) (z (ambientLabels line)) := by
  rw [definition514ComponentIndicatorInputDensity_product M Hprev context
    ambientLabels ambientRealization componentLabels base localContext
      baseClosure reducesToComponent factor z]
  rw [definition514MoleculeReductionIndicator_product_eq_ambient M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      baseClosure reducesToAmbient reducesToComponent hfactorizes z]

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

/-- The ambient molecule-indicator input density is summable on every genuine
ambient flow fiber once the exact reduction-factorization and component
support-injectivity hypotheses are supplied. -/
theorem definition514AmbientIndicatorInputFlowFiberSummable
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
        moleculeReductionIndicator
            (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
              ambientRealization)
            reducesToAmbient input *
          ∏ line : M.1.data.incidence.Line,
            if M.1.labels line ∈ Hprev then 1
            else factor (M.1.labels line) (input (ambientLabels line))) := by
  have hproduct :=
    definition514ComponentIndicatorInputFlowFiberSummable M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined reducesToComponent factor time
          indicatorSupportInjective
  intro output
  refine (hproduct output).congr ?_
  intro input
  exact congrArg
    (fun value : ℝ => value *
      ∏ line : M.1.data.incidence.Line,
        if M.1.labels line ∈ Hprev then 1
        else factor (M.1.labels line) (input.1 (ambientLabels line)))
    (definition514MoleculeReductionIndicator_product_eq_ambient M Hprev
      context ambientLabels ambientRealization componentLabels base localContext
        (fun part => hclosure part base) reducesToAmbient reducesToComponent
          hfactorizes input.1)

/-- With the same explicit semantic hypotheses, the true ambient signed flow
operator on the ambient molecule indicator and inherited input tensor is the
product of the true component signed operators. -/
theorem definition514AmbientIndicatorInputFlowOperator_eq_prod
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
          moleculeReductionIndicator
              (definition514AmbientCertifiedPrescribedFlow M context
                ambientLabels ambientRealization)
              reducesToAmbient input *
            ∏ line : M.1.data.incidence.Line,
              if M.1.labels line ∈ Hprev then 1
              else factor (M.1.labels line) (input (ambientLabels line)))
        (definition514AmbientIndicatorInputFlowFiberSummable M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            hclosure hwellDefined reducesToAmbient reducesToComponent
              hfactorizes factor time indicatorSupportInjective) z =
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
    funext input
    rw [definition514MoleculeReductionIndicator_product_eq_ambient M Hprev
      context ambientLabels ambientRealization componentLabels base localContext
        (fun part => hclosure part base) reducesToAmbient reducesToComponent
          hfactorizes input]
  have hcomponent :=
    definition514ComponentIndicatorInputFlowOperator_eq_prod M Hprev
      context ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined reducesToComponent factor time
          indicatorSupportInjective z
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
          (definition514AmbientIndicatorInputFlowFiberSummable M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              hclosure hwellDefined reducesToAmbient reducesToComponent
                hfactorizes factor time indicatorSupportInjective) z =
        modifiedFlowOperator ambientRealization time
          (fun input =>
            (∏ part,
              moleculeReductionIndicator
                (definition514ComponentCertifiedPrescribedFlow M Hprev context
                  ambientLabels ambientRealization componentLabels base
                    localContext (fun p => hclosure p base) part)
                (reducesToComponent part)
                (definition514ReadNormalizedComponentConfiguration M Hprev
                  ambientLabels part (componentLabels part) input)) *
              ∏ line : M.1.data.incidence.Line,
                if M.1.labels line ∈ Hprev then 1
                else factor (M.1.labels line) (input (ambientLabels line)))
          (definition514ComponentIndicatorInputFlowFiberSummable M Hprev
            context ambientLabels ambientRealization componentLabels base
              localContext hclosure hwellDefined reducesToComponent factor time
                indicatorSupportInjective) z := by
    unfold modifiedFlowOperator
    exact tsum_congr fun input => congrFun hdensity input.1
  exact hleft.trans hcomponent

end

end Boltzmann.HardSphere
