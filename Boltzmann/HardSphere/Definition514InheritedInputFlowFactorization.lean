module

public import Boltzmann.HardSphere.Definition514InputMultiplierBridge
public import Boltzmann.HardSphere.Definition514ComponentFlowFiberProductTsum

/-!
# Conditional factorization of the inherited input under the component flow

the input-multiplier bridge identifies the canonical one-based product of inherited component input
multipliers with the original molecule's outside-`Hprev` input tensor.  the component flow-fiber product-sum theorem
factors a product density through the genuine ambient modified-flow fiber.
This file supplies the intervening zero-based representation bridge and then
specializes the component flow-fiber product-sum theorem to those inherited input multipliers.

Every semantic and analytic premise remains visible: component reduction must
be closed under restriction at every ambient input, every chosen local problem
must be pointwise well defined, and every displayed local flow fiber must be
finite.  No Penrose interaction multiplier, cumulant identity, or integral is
introduced here.  Thus the last theorem is a conditional input-transport
factorization shaped like one ingredient of (5.59)--(5.60), not either equation
and not Proposition 5.16.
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
    {d : ℕ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)

/-- On the zero-based ambient carrier used by the modified dynamics, the
product of all inherited actual-component input multipliers is exactly the
original outside-`Hprev` input tensor.  The equality is transported through
the literal one-based/zero-based configuration equivalence. -/
theorem definition514NormalizedInheritedInputProduct_eq_original
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (factor : ℕ → PhasePoint d → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    (∏ part : Option (Definition514SingleRoot M Hprev),
      definition514InheritedComponentInputMultiplier M Hprev d part
        (componentLabels part) factor
        (definition514ReadNormalizedComponentConfiguration M Hprev
          ambientLabels part (componentLabels part) z)) =
      ∏ line : M.1.data.incidence.Line,
        if M.1.labels line ∈ Hprev then 1
        else factor (M.1.labels line) (z (ambientLabels line)) := by
  let oneBased :=
    (definition51FullConfigurationEquiv d M.1.data.incidence.lineCount).symm z
  have hinput := definition514PaperComponentInputMultiplierProduct_eq_original
    M Hprev ambientLabels d componentLabels factor oneBased
  rw [definition514PaperComponentMultiplierProductOnAmbient_eq] at hinput
  rw [Fintype.prod_option]
  rw [mul_comm]
  have hcoordinate
      (i : Fin M.1.data.incidence.lineCount) :
      definition46ParticleLabelEquivFin M.1.data.incidence.lineCount
          (definition46FinToParticleLabel i) = i :=
    (definition46ParticleLabelEquivFin
      M.1.data.incidence.lineCount).apply_symm_apply i
  simpa [definition514ComponentMultiplierOnAmbient,
    definition514ReadNormalizedComponentConfiguration,
    definition514RawConfigurationOfAmbient, definition51FullConfigurationEquiv,
    finiteLabelConfigurationEquiv, oneBased, hcoordinate] using hinput

/-- The exact outside-`Hprev` input tensor is summable on every genuine ambient
flow fiber whenever every genuine local component fiber is finite. -/
theorem definition514AmbientInheritedInputFlowFiberSummable
    {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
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
    (factor : ℕ → PhasePoint d → ℝ)
    (time : ℝ≥0)
    (hfinite : ∀ part localOutput, Finite (ModifiedFlowPreimage
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part) time localOutput)) :
    ModifiedFlowFiberSummable ambientRealization time
      (fun input => ∏ line : M.1.data.incidence.Line,
        if M.1.labels line ∈ Hprev then 1
        else factor (M.1.labels line) (input (ambientLabels line))) := by
  have hproduct := definition514AmbientProductDensityFlowFiberSummable
    M Hprev context ambientLabels ambientRealization componentLabels base
      localContext hclosure hwellDefined time
      (fun part => definition514InheritedComponentInputMultiplier M Hprev d part
        (componentLabels part) factor) hfinite
  rw [show (fun input => ∏ part : Option (Definition514SingleRoot M Hprev),
      definition514InheritedComponentInputMultiplier M Hprev d part
        (componentLabels part) factor
        (definition514ReadNormalizedComponentConfiguration M Hprev
          ambientLabels part (componentLabels part) input)) =
      (fun input => ∏ line : M.1.data.incidence.Line,
        if M.1.labels line ∈ Hprev then 1
        else factor (M.1.labels line) (input (ambientLabels line))) by
    funext input
    exact definition514NormalizedInheritedInputProduct_eq_original
      M Hprev ambientLabels componentLabels factor input] at hproduct
  exact hproduct

/-- The genuine ambient signed modified-flow operator applied to the literal
outside-`Hprev` input tensor equals the product of the genuine local signed
operators applied to the inherited component input multipliers. -/
theorem definition514AmbientInheritedInputFlowOperator_eq_prod
    {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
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
    (factor : ℕ → PhasePoint d → ℝ)
    (time : ℝ≥0)
    (hfinite : ∀ part localOutput, Finite (ModifiedFlowPreimage
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part) time localOutput))
    (z : Configuration d M.1.data.incidence.lineCount) :
    modifiedFlowOperator ambientRealization time
        (fun input => ∏ line : M.1.data.incidence.Line,
          if M.1.labels line ∈ Hprev then 1
          else factor (M.1.labels line) (input (ambientLabels line)))
        (definition514AmbientInheritedInputFlowFiberSummable M Hprev
          ambientLabels context ambientRealization componentLabels base
            localContext hclosure hwellDefined factor time hfinite) z =
      ∏ part,
        modifiedFlowOperator
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time
          (definition514InheritedComponentInputMultiplier M Hprev d part
            (componentLabels part) factor)
          (fun localOutput => by
            letI : Finite (ModifiedFlowPreimage
              (definition514ComponentRealizationFamily M Hprev context
                ambientLabels ambientRealization componentLabels base
                  localContext (fun p => hclosure p base) part) time
              localOutput) := hfinite part localOutput
            exact Summable.of_finite)
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part) := by
  have hproduct := definition514AmbientProductFlowOperator_eq_prod
    M Hprev context ambientLabels ambientRealization componentLabels base
      localContext hclosure hwellDefined time
      (fun part => definition514InheritedComponentInputMultiplier M Hprev d part
        (componentLabels part) factor) hfinite z
  simpa only [definition514NormalizedInheritedInputProduct_eq_original]
    using hproduct

end

end Boltzmann.HardSphere
