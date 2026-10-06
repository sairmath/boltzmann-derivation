module

public import Boltzmann.HardSphere.Definition514ComponentFlowProjection

/-!
# Simultaneous component coordinates and product-flow conjugacy

The component-flow projection theorem proves the exact commuting projection square for one actual
Definition-5.14 component.  Here the actual residual/single-component line
decoder and the supplied normalized charts are assembled into an explicit
equivalence between the complete ambient configuration and the dependent
family of all component configurations.  Its forward map is proved to be the
family of normalized component readers, so this is a representation bridge rather than a
cardinality replacement.

If semantic reduction is closed under every component restriction at every
ambient base and each local prescribed dynamics is pointwise well defined,
the complement-independence theorem makes the selected local realizations independent of the frozen
complement.  Under precisely those explicit hypotheses, the ambient flow is
conjugate to the dependent product of the genuine local flows.

Neither semantic closure nor local well-definedness is derived here.  Thus
the final theorem is the exact conditional product-flow bridge needed before
flow-fiber factorization; it is not an unconditional equation (5.59),
Definition 5.14, or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (ambientRealization : ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty context ambientLabels))

/-- The dependent family of normalized component indices is exactly the
ambient normalized index carrier, through the actual canonical component-line decoder. -/
def definition514ComponentIndexFamilyEquiv
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence) :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount) ≃
      Fin M.1.data.incidence.lineCount :=
  (Equiv.sigmaCongrRight fun part => (componentLabels part).symm).trans
    ((definition514ComponentLinesEquiv M Hprev).trans ambientLabels)

/-- The complete ambient normalized configuration is explicitly equivalent
to the dependent family of all actual component configurations. -/
def definition514ComponentConfigurationFamilyEquiv
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence) :
    Configuration d M.1.data.incidence.lineCount ≃
      ((part : Option (Definition514SingleRoot M Hprev)) →
        Configuration d
          (definition514ComponentPart M Hprev part).data.incidence.lineCount) :=
  (Equiv.arrowCongr
      (definition514ComponentIndexFamilyEquiv M Hprev ambientLabels
        componentLabels)
      (Equiv.refl (Boltzmann.PhasePoint d))).symm.trans
    (Equiv.piCurry fun _ _ => Boltzmann.PhasePoint d)

/-- Evaluation of the family equivalence is literally the normalized
component reader at the same ambient coordinate. -/
theorem definition514ComponentConfigurationFamilyEquiv_apply
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (z : Configuration d M.1.data.incidence.lineCount)
    (part : Option (Definition514SingleRoot M Hprev))
    (localIndex : Fin
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
        componentLabels z part localIndex =
      definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
        part (componentLabels part) z localIndex :=
  rfl

/-- The full forward equivalence is the family of exact normalized component
readers, including an empty residual component if it occurs. -/
theorem definition514ComponentConfigurationFamilyEquiv_eq_read
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
        componentLabels z =
      fun part =>
        definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
          part (componentLabels part) z := by
  funext part localIndex
  exact definition514ComponentConfigurationFamilyEquiv_apply M Hprev
    ambientLabels componentLabels z part localIndex

/-- Reassembling all exact component readers recovers the literal original
ambient configuration. -/
theorem definition514ComponentConfigurationFamilyEquiv_symm_read
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (z : Configuration d M.1.data.incidence.lineCount) :
    (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
      componentLabels).symm
        (fun part =>
          definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) z) = z := by
  rw [← definition514ComponentConfigurationFamilyEquiv_eq_read M Hprev
    ambientLabels componentLabels z]
  exact (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
    componentLabels).symm_apply_apply z

/-- The genuine local realization family selected at one frozen ambient base.
Its dependence on closure evidence is retained in the type. -/
def definition514ComponentRealizationFamily
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : (part : Option (Definition514SingleRoot M Hprev)) →
      CMoleculePrescriptionContext d
        (definition514ComponentPart M Hprev part).data epsilon tau)
    (hclosure : ∀ part,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) base
          (localContext part)) :
    (part : Option (Definition514SingleRoot M Hprev)) →
      ModifiedDynamicsRealization epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) :=
  fun part =>
    definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
      context ambientLabels ambientRealization part (componentLabels part) base
        (localContext part) (hclosure part)

/-- Pointwise product of the genuine component flow maps selected at a fixed
ambient base. -/
def definition514ComponentProductFlowMap
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : (part : Option (Definition514SingleRoot M Hprev)) →
      CMoleculePrescriptionContext d
        (definition514ComponentPart M Hprev part).data epsilon tau)
    (hclosure : ∀ part,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) base
          (localContext part))
    (time : ℝ≥0) :
    ((part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount) →
    ((part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount) :=
  fun localZ part =>
    modifiedFlowMap
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext hclosure part)
      time (localZ part)

/-- Under universal semantic restriction closure and exact local uniqueness,
the ambient flow is conjugate through the literal configuration-family
equivalence to the dependent product of genuine local flows. -/
theorem definition514ComponentProductFlowMap_conjugacy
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
    (time : ℝ≥0)
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
        componentLabels (modifiedFlowMap ambientRealization time z) =
      definition514ComponentProductFlowMap M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun part => hclosure part base) time
        (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels z) := by
  rw [definition514ComponentConfigurationFamilyEquiv_eq_read M Hprev
    ambientLabels componentLabels]
  rw [definition514ComponentConfigurationFamilyEquiv_eq_read M Hprev
    ambientLabels componentLabels]
  funext part
  change
    definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
        part (componentLabels part) (modifiedFlowMap ambientRealization time z) =
      modifiedFlowMap
        (definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
          context ambientLabels ambientRealization part (componentLabels part)
            base (localContext part) (hclosure part base)) time
        (definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
          part (componentLabels part) z)
  symm
  calc
    modifiedFlowMap
        (definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
          context ambientLabels ambientRealization part (componentLabels part)
            base (localContext part) (hclosure part base)) time
        (definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
          part (componentLabels part) z) =
      modifiedFlowMap
        (definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
          context ambientLabels ambientRealization part (componentLabels part)
            z (localContext part) (hclosure part z)) time
        (definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
          part (componentLabels part) z) :=
      definition514ComponentFlowMap_independent_of_complement M Hprev context
        ambientLabels ambientRealization part (componentLabels part)
          (localContext part) (hwellDefined part) base z (hclosure part base)
            (hclosure part z) time
            (definition514ReadNormalizedComponentConfiguration M Hprev
              ambientLabels part (componentLabels part) z)
    _ = definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
        part (componentLabels part) (modifiedFlowMap ambientRealization time z) :=
      definition514ComponentRealization_flowMap_projection M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part) (hclosure part z) time

end

end Boltzmann.HardSphere
