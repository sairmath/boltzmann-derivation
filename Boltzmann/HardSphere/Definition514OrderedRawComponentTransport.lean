module

public import Boltzmann.HardSphere.Definition514OrderedComponentTransportComposition

/-!
# Full ordered raw component transport on arbitrary inputs

This is the raw-transport counterpart of the signed associated-transport
composition. Each local operator is exactly the existing transportOperator,
with neither a reduction indicator nor an overlap sign inserted. Its raw
fiber is finite by the existing universal-summability field. The public
finite ordered-kernel theorem applies with weight 1 and therefore yields
one sum over the genuine full dependent family of component raw fibers.

The actual singles-first, residual-last list, its empty residual slot, all
configuration carriers and the ordered block replacements are unchanged.
No separability or extra convergence premise is used. This local composition
is not yet an ambient raw-flow identity and is not the physical Penrose
operator: the truncated indicator and AL-prime factors in equation (5.29)
remain separate physical obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

private theorem rawTransportOperator_apply_tau
    {d ell : ℕ} {molecule : Definition57OneLayerMolecule ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition57AssociatedTransportRealization d ell molecule epsilon tau)
    (f : Configuration d molecule.molecule.data.incidence.lineCount → ℝ)
    (z : Configuration d molecule.molecule.data.incidence.lineCount) :
    realization.transportOperator f z =
      ∑' input : ModifiedFlowPreimage realization.flow.dynamics.realization tau.1 z,
        f input.1 := by
  change (∑' input : ModifiedFlowPreimage realization.flow.dynamics.realization
    (associatedTransportTime molecule.molecule.data tau.1) z, f input.1) = _
  rw [definition57AssociatedTransportTime_eq_tau]

private theorem conjugateRawOrderedOperators {Source Target : Type*}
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
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (realization : (part : Option (Definition514SingleRoot M Hprev)) →
      Definition57AssociatedTransportRealization d ell
        (definition514ActualComponentOneLayerMolecule M Hprev part) epsilon tau)

/-- The exact paper-order composition of the actual raw component transport
lifts on an arbitrary input, with the genuine full dependent fiber family
and the unchanged ordered block replacements. No indicator or sign occurs. -/
theorem definition514PaperRawComponentLifts_arbitraryInput
    (f : Definition51FullConfiguration d M.1.data.incidence.lineCount → ℝ)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition57ComposeOperators
        ((definition514PaperComponentOrder M Hprev).map fun part =>
          definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
            (componentLabels part) (realization part).transportOperator) f z =
      ∑' inputs : (part : Option (Definition514SingleRoot M Hprev)) →
          ModifiedFlowPreimage (realization part).flow.dynamics.realization tau.1
            (definition514ReadComponentConfiguration M Hprev ambientLabels d
              part (componentLabels part) z),
        f ((definition514PaperComponentOrder M Hprev).foldl
          (fun current part => definition514ReplaceComponentConfiguration M Hprev
            ambientLabels d part (componentLabels part) (inputs part).1 current) z) := by
  let Fiber := fun part : Option (Definition514SingleRoot M Hprev) =>
    ModifiedFlowPreimage (realization part).flow.dynamics.realization tau.1
      (definition514ReadComponentConfiguration M Hprev ambientLabels d part
        (componentLabels part) z)
  letI : ∀ part, Finite (Fiber part) := fun part =>
    (realization part).finite_modifiedFlowPreimage_atTau
      (definition514ReadComponentConfiguration M Hprev ambientLabels d part
        (componentLabels part) z)
  let operator := fun part => definition514ComponentBareLiftOnAmbient M Hprev
    ambientLabels d part (componentLabels part) (realization part).transportOperator
  let replace := fun part (input : Fiber part) current =>
    definition514ReplaceComponentConfiguration M Hprev ambientLabels d part
      (componentLabels part) input.1 current
  let allowed := fun part current =>
    definition514ReadComponentConfiguration M Hprev ambientLabels d part
      (componentLabels part) current =
    definition514ReadComponentConfiguration M Hprev ambientLabels d part
      (componentLabels part) z
  have evaluate : ∀ part input current, allowed part current →
      operator part input current =
        ∑' localInput : Fiber part, (1 : ℝ) * input (replace part localInput current) := by
    intro part input current same
    have formula := (definition514ComponentLift_apply M Hprev ambientLabels d part
      (componentLabels part) (realization part).transportOperator input current).trans
      (rawTransportOperator_apply_tau (realization part)
        (fun localZ => input (definition514ReplaceComponentConfiguration M Hprev
          ambientLabels d part (componentLabels part) localZ current))
        (definition514ReadComponentConfiguration M Hprev ambientLabels d part
          (componentLabels part) current))
    change definition514ReadComponentConfiguration M Hprev ambientLabels d part
      (componentLabels part) current = _ at same
    rw [same] at formula
    simp only [one_mul]
    exact formula
  have preserve : ∀ selected changed, selected ≠ changed →
      ∀ input current, allowed selected current →
        allowed selected (replace changed input current) := by
    intro selected changed distinct input current same
    exact (definition514ReadComponentConfiguration_replace_other M Hprev ambientLabels d
      selected changed distinct (componentLabels selected) (componentLabels changed)
        input.1 current).trans same
  have kernel := definition514FiniteOrderedCompleteKernel operator
    (fun _ _ => (1 : ℝ)) replace allowed evaluate preserve f
    (definition514PaperComponentOrder M Hprev)
    (definition514PaperComponentOrder_spec M Hprev).1
    (definition514PaperComponentOrder_spec M Hprev).2.2.1 z (fun _ => rfl)
  simpa only [List.prod_map_one, one_mul] using kernel

/-- The same full raw-transport identity on the original normalized ambient
carrier, transported through the existing full-configuration equivalence. -/
theorem definition514PaperNormalizedRawComponentLifts_arbitraryInput
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition57ComposeOperators
        ((definition514PaperComponentOrder M Hprev).map fun part =>
          definition514LiftedComponentOperator M Hprev d ambientLabels part
            (componentLabels part) (realization part).transportOperator) f z =
      ∑' inputs : (part : Option (Definition514SingleRoot M Hprev)) →
          ModifiedFlowPreimage (realization part).flow.dynamics.realization tau.1
            (definition514ComponentConfigurationAt M Hprev d ambientLabels
              part (componentLabels part) z),
        f (definition51FullConfigurationEquiv d M.1.data.incidence.lineCount
          ((definition514PaperComponentOrder M Hprev).foldl
            (fun current part => definition514ReplaceComponentConfiguration M Hprev
              ambientLabels d part (componentLabels part) (inputs part).1 current)
            ((definition51FullConfigurationEquiv d M.1.data.incidence.lineCount).symm z))) := by
  let coordinate := definition51FullConfigurationEquiv d M.1.data.incidence.lineCount
  let operators := (definition514PaperComponentOrder M Hprev).map fun part =>
    definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
      (componentLabels part) (realization part).transportOperator
  have conjugated := congrArg
    (fun operator : Definition57LinearOperator
      (Configuration d M.1.data.incidence.lineCount) => operator f z)
    (conjugateRawOrderedOperators coordinate operators)
  simp only [operators, List.map_map] at conjugated
  refine conjugated.symm.trans ?_
  have oneBased := definition514PaperRawComponentLifts_arbitraryInput M Hprev
    ambientLabels d componentLabels realization (fun current => f (coordinate current))
    (coordinate.symm z)
  have readers :
      (fun part => definition514ReadComponentConfiguration M Hprev ambientLabels d
        part (componentLabels part) (coordinate.symm z)) =
      (fun part => definition514ComponentConfigurationAt M Hprev d ambientLabels
        part (componentLabels part) z) := by
    funext part
    exact (definition514ReadComponentConfiguration_eq_normalized M Hprev
      ambientLabels d part (componentLabels part) (coordinate.symm z)).trans
        (congrArg (definition514ComponentConfigurationAt M Hprev d ambientLabels
          part (componentLabels part)) (coordinate.apply_symm_apply z))
  let evaluate : ((part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount) → ℝ :=
    fun outputs => ∑' inputs : (part : Option (Definition514SingleRoot M Hprev)) →
        ModifiedFlowPreimage (realization part).flow.dynamics.realization tau.1
          (outputs part),
      f (coordinate ((definition514PaperComponentOrder M Hprev).foldl
        (fun current part => definition514ReplaceComponentConfiguration M Hprev
          ambientLabels d part (componentLabels part) (inputs part).1 current)
        (coordinate.symm z)))
  exact oneBased.trans (congrArg evaluate readers)

end

end Boltzmann.HardSphere
