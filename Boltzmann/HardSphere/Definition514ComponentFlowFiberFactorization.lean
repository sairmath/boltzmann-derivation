module

public import Boltzmann.HardSphere.Definition514ComponentProductFlowConjugacy
public import Boltzmann.HardSphere.Proposition512Equation536CurrentLayerBridge

/-!
# Exact factorization of a component product-flow fiber

The product-flow theorem conditionally conjugates the genuine ambient flow to the dependent
product of the genuine local component flows.  This file first proves the
set-theoretic fact that a fiber of a dependent pointwise product map is
equivalent to the dependent family of its individual fibers.  Composing that
equivalence with the exact component-configuration bridge identifies every ambient
flow fiber with the family of actual component-flow fibers.

The equivalence is explicit in both directions and its value formulas retain
the actual component readers.  Semantic reduction-restriction closure and
local pointwise well-definedness remain hypotheses.  No summability or Fubini
claim is made here, and no aggregate fiber identity is used to infer a
termwise statement.  Hence this is a conditional carrier factorization, not
yet equation (5.59) or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

/-- A fiber of a dependent pointwise product map is exactly the dependent
family of its coordinate fibers. -/
def definition514PiFlowPreimageEquiv
    {ι : Type*} {X : ι → Type*}
    (flow : (i : ι) → X i → X i)
    (output : (i : ι) → X i) :
    Definition55FlowPreimage (fun input i => flow i (input i)) output ≃
      ((i : ι) → Definition55FlowPreimage (flow i) (output i)) where
  toFun input := fun i => ⟨input.1 i, congrFun input.2 i⟩
  invFun input := ⟨fun i => (input i).1, funext fun i => (input i).2⟩
  left_inv input := by
    apply Subtype.ext
    rfl
  right_inv input := by
    funext i
    apply Subtype.ext
    rfl

@[simp]
theorem definition514PiFlowPreimageEquiv_apply_val
    {ι : Type*} {X : ι → Type*}
    (flow : (i : ι) → X i → X i)
    (output : (i : ι) → X i)
    (input : Definition55FlowPreimage (fun z i => flow i (z i)) output)
    (i : ι) :
    (definition514PiFlowPreimageEquiv flow output input i).1 = input.1 i :=
  rfl

@[simp]
theorem definition514PiFlowPreimageEquiv_symm_val
    {ι : Type*} {X : ι → Type*}
    (flow : (i : ι) → X i → X i)
    (output : (i : ι) → X i)
    (input : (i : ι) → Definition55FlowPreimage (flow i) (output i)) :
    ((definition514PiFlowPreimageEquiv flow output).symm input).1 =
      fun i => (input i).1 :=
  rfl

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

/-- The fiber of the actual component product flow is the dependent family
of the genuine local realization fibers. -/
def definition514ComponentProductFlowPreimageEquiv
    (time : ℝ≥0)
    (output : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    Definition55FlowPreimage
        (definition514ComponentProductFlowMap M Hprev context ambientLabels
          ambientRealization componentLabels base localContext baseClosure time)
        output ≃
      ((part : Option (Definition514SingleRoot M Hprev)) →
        ModifiedFlowPreimage
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext baseClosure
              part) time (output part)) :=
  definition514PiFlowPreimageEquiv
    (fun part => modifiedFlowMap
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext baseClosure part)
      time) output

@[simp]
theorem definition514ComponentProductFlowPreimageEquiv_apply_val
    (time : ℝ≥0)
    (output : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (input : Definition55FlowPreimage
      (definition514ComponentProductFlowMap M Hprev context ambientLabels
        ambientRealization componentLabels base localContext baseClosure time)
      output)
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentProductFlowPreimageEquiv M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        baseClosure time output input part).1 = input.1 part :=
  rfl

/-- Under the exact product-flow hypotheses, every genuine ambient flow fiber is
explicitly equivalent to the dependent family of genuine component fibers. -/
def definition514AmbientFlowPreimageEquivComponentFibers
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)
    (time : ℝ≥0)
    (z : Configuration d M.1.data.incidence.lineCount) :
    ModifiedFlowPreimage ambientRealization time z ≃
      ((part : Option (Definition514SingleRoot M Hprev)) →
        ModifiedFlowPreimage
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext baseClosure
              part) time
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part)) :=
  (definition512FlowPreimageEquiv
    (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
      componentLabels)
    (modifiedFlowMap ambientRealization time)
    (definition514ComponentProductFlowMap M Hprev context ambientLabels
      ambientRealization componentLabels base localContext baseClosure time)
    (definition514ComponentProductFlowMap_conjugacy M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined time) z).trans
    (definition514ComponentProductFlowPreimageEquiv M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        baseClosure time
        (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels z))

@[simp]
theorem definition514AmbientFlowPreimageEquivComponentFibers_apply_val
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)
    (time : ℝ≥0)
    (z : Configuration d M.1.data.incidence.lineCount)
    (input : ModifiedFlowPreimage ambientRealization time z)
    (part : Option (Definition514SingleRoot M Hprev)) :
    ((definition514AmbientFlowPreimageEquivComponentFibers M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        baseClosure hclosure hwellDefined time z input) part).1 =
      definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
        part (componentLabels part) input.1 :=
  rfl

@[simp]
theorem definition514AmbientFlowPreimageEquivComponentFibers_symm_val
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)
    (time : ℝ≥0)
    (z : Configuration d M.1.data.incidence.lineCount)
    (input : (part : Option (Definition514SingleRoot M Hprev)) →
      ModifiedFlowPreimage
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext baseClosure part)
        time
        (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels z part)) :
    ((definition514AmbientFlowPreimageEquivComponentFibers M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        baseClosure hclosure hwellDefined time z).symm input).1 =
      (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
        componentLabels).symm (fun part => (input part).1) :=
  rfl

end

end Boltzmann.HardSphere
