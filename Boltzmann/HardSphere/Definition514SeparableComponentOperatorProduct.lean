module

public import Boltzmann.HardSphere.Definition514LocalizedOperatorFactorization

/-!
# Actual lifted linear operators on separable component inputs

The operator product in (5.59), printed p. 52, must act on the product of
the actual component inputs in (5.60). Existing component supports and
configuration replacement maps give exact locality on those carriers.
Here arbitrary supplied local linear operators, lifted by the EXISTING
restricted-coordinate construction, act on a separable input by applying
each operator to its own factor.

Only linearity and actual support disjointness are used. No two arbitrary
local operators are commuted and no infinite sums are interchanged. The
residual factor is kept even for an empty residual configuration. These
theorems identify no local operator with a physical flow or Penrose operator;
the actual carrier-exact equation-(5.14)/(5.59) law remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence) (d : ℕ)

/-- A product of factors from other actual components is unchanged when
one component's coordinates are replaced. Repeated outside factors are
retained; only the changed component must be absent. -/
theorem definition514ComponentProduct_replace_other
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (changed : Option (Definition514SingleRoot M Hprev))
    (parts : List (Option (Definition514SingleRoot M Hprev)))
    (absent : changed ∉ parts)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev changed).data.incidence.lineCount)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
        componentLabels multiplier parts
        (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
          changed (componentLabels changed) localZ z) =
      definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
        componentLabels multiplier parts z := by
  unfold definition514ComponentMultiplierProductOnAmbient
  apply congrArg List.prod
  apply List.map_congr_left
  intro selected member
  have different : selected ≠ changed := by
    intro equal
    exact absent (equal ▸ member)
  exact congrArg (multiplier selected)
    (definition514ReadComponentConfiguration_replace_other M Hprev ambientLabels d
      selected changed different (componentLabels selected) (componentLabels changed)
      localZ z)

/-- One actual lifted linear operator acts on its own input factor and
leaves an arbitrary product of other-component factors outside. -/
theorem definition514ComponentBareLift_separatedInput
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (changed : Option (Definition514SingleRoot M Hprev))
    (operator : Definition57LinearOperator (Configuration d
      (definition514ComponentPart M Hprev changed).data.incidence.lineCount))
    (input : Configuration d
      (definition514ComponentPart M Hprev changed).data.incidence.lineCount → ℝ)
    (parts : List (Option (Definition514SingleRoot M Hprev)))
    (absent : changed ∉ parts)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d changed
        (componentLabels changed) operator
        (fun point => input (definition514ReadComponentConfiguration M Hprev
          ambientLabels d changed (componentLabels changed) point) *
          definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
            componentLabels multiplier parts point) z =
      operator input (definition514ReadComponentConfiguration M Hprev ambientLabels d
        changed (componentLabels changed) z) *
        definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
          componentLabels multiplier parts z := by
  rw [definition514ComponentBareLiftOnAmbient, definition514ComponentLift_apply]
  have localInput :
      (fun localZ => input (definition514ReadComponentConfiguration M Hprev
          ambientLabels d changed (componentLabels changed)
          (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
            changed (componentLabels changed) localZ z)) *
        definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
          componentLabels multiplier parts
          (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
            changed (componentLabels changed) localZ z)) =
      definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
        componentLabels multiplier parts z • input := by
    funext localZ
    rw [definition514ReadComponentConfiguration_replace_self,
      definition514ComponentProduct_replace_other M Hprev ambientLabels d
        componentLabels multiplier changed parts absent]
    exact mul_comm _ _
  rw [localInput, map_smul]
  exact mul_comm _ _

/-- An ordered duplicate-free block of the existing arbitrary linear
component lifts sends the product of its input factors to the product of
their local outputs. The operator order is unchanged. -/
theorem definition514ComposeComponentBareLifts_separableInput
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (operator : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (input : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (parts : List (Option (Definition514SingleRoot M Hprev)))
    (nodup : parts.Nodup) :
    definition57ComposeOperators (parts.map fun part =>
        definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
          (componentLabels part) (operator part))
        (definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
          componentLabels input parts) =
      definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
        componentLabels (fun part => operator part (input part)) parts := by
  induction parts with
  | nil => rfl
  | cons first rest ih =>
      have absent : first ∉ rest := (List.nodup_cons.mp nodup).1
      have restNodup : rest.Nodup := (List.nodup_cons.mp nodup).2
      let firstMultiplier := definition57MultiplicationOperator
        (definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d first
          (componentLabels first) (input first))
      have commutes : Definition57OperatorsCommute
          (definition57ComposeOperators (rest.map fun part =>
            definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
              (componentLabels part) (operator part))) firstMultiplier := by
        apply definition57ComposeOperators_commutes_with
        intro lifted member
        obtain ⟨part, partMember, rfl⟩ := List.mem_map.mp member
        have different : first ≠ part := by
          intro equal
          exact absent (equal.symm ▸ partMember)
        exact definition514ComponentLift_commutesWith_otherMultiplication
          M Hprev ambientLabels d part first different
          (componentLabels part) (componentLabels first) (operator part) (input first)
      have swapped := congrArg
        (fun combined : Definition57LinearOperator
          (Definition51FullConfiguration d M.1.data.incidence.lineCount) =>
          combined (definition514ComponentMultiplierProductOnAmbient M Hprev
            ambientLabels d componentLabels input rest)) commutes
      change definition57ComposeOperators (rest.map fun part =>
          definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
            (componentLabels part) (operator part))
          (firstMultiplier (definition514ComponentMultiplierProductOnAmbient M Hprev
            ambientLabels d componentLabels input rest)) =
        firstMultiplier (definition57ComposeOperators (rest.map fun part =>
          definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
            (componentLabels part) (operator part))
          (definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
            componentLabels input rest)) at swapped
      funext z
      change definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d first
          (componentLabels first) (operator first)
          (definition57ComposeOperators (rest.map fun part =>
            definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
              (componentLabels part) (operator part))
            (firstMultiplier (definition514ComponentMultiplierProductOnAmbient M Hprev
              ambientLabels d componentLabels input rest))) z = _
      rw [swapped, ih restNodup]
      exact definition514ComponentBareLift_separatedInput M Hprev ambientLabels d
        componentLabels (fun part => operator part (input part)) first
        (operator first) (input first) rest absent z

/-- The actual singles-first, residual-last order satisfies the required
nodup law, so all component inputs factor without an additional ordering
or coverage premise. The residual is present even when empty. -/
theorem definition514PaperComposeComponentBareLifts_separableInput
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (operator : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (input : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ) :
    definition57ComposeOperators ((definition514PaperComponentOrder M Hprev).map fun part =>
        definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
          (componentLabels part) (operator part))
        (definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
          componentLabels input (definition514PaperComponentOrder M Hprev)) =
      definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
        componentLabels (fun part => operator part (input part))
        (definition514PaperComponentOrder M Hprev) :=
  definition514ComposeComponentBareLifts_separableInput M Hprev ambientLabels d
    componentLabels operator input (definition514PaperComponentOrder M Hprev)
    (definition514PaperComponentOrder_spec M Hprev).1

end

end Boltzmann.HardSphere
