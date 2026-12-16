module

public import Boltzmann.HardSphere.Definition514SeparableComponentOperatorProduct
public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactNaturality

/-!
# Separable-input factorization on the original normalized carrier

The component-linear-operator theorem uses the literal one-based ambient
configuration, while the carrier-exact Penrose interface uses the original
zero-based `Configuration`. Their existing full-configuration equivalence
is used here to conjugate the unchanged ordered operator composition.
The actual component readers and product inputs agree through that SAME
coordinate chart. No new configuration carrier or assumed input equality
is introduced.

Thus the existing normalized lifted component operators send a separable
input to the product of their local outputs. The canonical paper order
supplies nodup and keeps the residual, even when empty. As in the
one-based theorem, no two arbitrary operators commute and no signed sums
are interchanged. The physical equation-(5.14)/(5.59) operator identity,
printed pp. 41--42 and 52, is still a separate obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

private theorem conjugateCompose {Source Target : Type*}
    (coordinate : Target ≃ Source)
    (operators : List (Definition57LinearOperator Target)) :
    definition57ConjugateLinearOperator coordinate
        (definition57ComposeOperators operators) =
      definition57ComposeOperators
        (operators.map (definition57ConjugateLinearOperator coordinate)) := by
  induction operators with
  | nil =>
      ext f z
      change f (coordinate (coordinate.symm z)) = f z
      exact congrArg f (coordinate.apply_symm_apply z)
  | cons first rest ih =>
      simp only [definition57ComposeOperators_cons, List.map_cons]
      rw [definition57ConjugateLinearOperator_comp, ih]

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence) (d : ℕ)

/-- The original one-based and normalized component readers use the same
actual line decoder, through the existing full-configuration equivalence. -/
theorem definition514ReadComponentConfiguration_eq_normalized
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ReadComponentConfiguration M Hprev ambientLabels d part labels z =
      definition514ComponentConfigurationAt M Hprev d ambientLabels part labels
        (definition51FullConfigurationEquiv d M.1.data.incidence.lineCount z) := rfl

/-- The existing normalized lifted operators act on the exact normalized
product input by applying each local operator to its own factor. -/
theorem definition514ComposeNormalizedComponentLifts_separableInput
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (operator : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (input : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (parts : List (Option (Definition514SingleRoot M Hprev)))
    (nodup : parts.Nodup)
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition57ComposeOperators (parts.map fun part =>
        definition514LiftedComponentOperator M Hprev d ambientLabels part
          (componentLabels part) (operator part))
        (definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
          componentLabels input parts) z =
      definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
        componentLabels (fun part => operator part (input part)) parts z := by
  let coordinate := definition51FullConfigurationEquiv d M.1.data.incidence.lineCount
  let bare := parts.map fun part =>
    definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
      (componentLabels part) (operator part)
  have conjugated := conjugateCompose coordinate bare
  simp only [bare, List.map_map] at conjugated
  change definition57ConjugateLinearOperator coordinate
      (definition57ComposeOperators bare) =
    definition57ComposeOperators (parts.map fun part =>
      definition514LiftedComponentOperator M Hprev d ambientLabels part
        (componentLabels part) (operator part)) at conjugated
  rw [← conjugated, definition57ConjugateLinearOperator_apply]
  have pullback : definition57PullbackFunction coordinate
      (definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
        componentLabels input parts) =
    definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
      componentLabels input parts := rfl
  rw [pullback]
  have factored := definition514ComposeComponentBareLifts_separableInput
    M Hprev ambientLabels d componentLabels operator input parts nodup
  change definition57ComposeOperators bare _ = _ at factored
  rw [factored]
  change definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
      componentLabels (fun part => operator part (input part)) parts
      (coordinate (coordinate.symm z)) = _
  rw [coordinate.apply_symm_apply]

/-- The actual complete paper order needs no extra nodup or component
coverage premise, on the original normalized ambient carrier. -/
theorem definition514PaperComposeNormalizedComponentLifts_separableInput
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (operator : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (input : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition57ComposeOperators ((definition514PaperComponentOrder M Hprev).map fun part =>
        definition514LiftedComponentOperator M Hprev d ambientLabels part
          (componentLabels part) (operator part))
        (definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
          componentLabels input (definition514PaperComponentOrder M Hprev)) z =
      definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
        componentLabels (fun part => operator part (input part))
        (definition514PaperComponentOrder M Hprev) z :=
  definition514ComposeNormalizedComponentLifts_separableInput M Hprev ambientLabels d
    componentLabels operator input (definition514PaperComponentOrder M Hprev)
    (definition514PaperComponentOrder_spec M Hprev).1 z

end

end Boltzmann.HardSphere
