module

public import Boltzmann.HardSphere.Definition514NormalizedSeparableOperatorProduct
public import Boltzmann.HardSphere.Definition514ComponentRestrictionTransport
public import Boltzmann.HardSphere.Proposition512Equation538UnsignedOperatorIntegral

/-!
# Two genuine component transports on arbitrary ambient inputs

The two operators below are the actual signed associated transports, not
arbitrary local linear maps. Their existing universal raw-summability field
forces both complete raw fibers to be finite. Finite Fubini therefore turns
their ordered composition into one sum on the product of those exact fibers.
Both reduction indicators, both overlap signs and the actual successive
component replacements remain visible. The input is an arbitrary ambient
function, not an inherited tensor or a separable component product.

This is a two-component analytic step towards the all-input transport part
of equations (5.14) and (5.59), printed pp. 41--42 and 52. The realizations
are supplied on the actual component molecules, but are not asserted to be
the restriction-compatible family of any ambient realization. In particular,
this file neither identifies the product fiber with an ambient flow fiber
nor claims an ambient associated/Penrose operator factorization. The stronger
legacy universal-summability assumption is not confused with injectivity on
the indicator support. No two operators are commuted.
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

/-- Package the literal component molecule as a one-layer molecule without
changing its labels, any incidence carrier, or any primitive data. -/
def definition514ActualComponentOneLayerMolecule
    (part : Option (Definition514SingleRoot M Hprev)) :
    Definition57OneLayerMolecule ell where
  molecule := definition514ComponentPart M Hprev part
  layer_positive := M.2.1.1
  lowestLayer_eq :=
    (congrArg (fun bounds : LayerBounds => bounds.ellLo)
      (definition514ActualComponentRestriction M Hprev part).bounds_eq).symm.trans
        M.2.1.2.1.1
  highestLayer_eq :=
    (congrArg (fun bounds : LayerBounds => bounds.ellHi)
      (definition514ActualComponentRestriction M Hprev part).bounds_eq).symm.trans
        M.2.1.2.1.2

/-- The one-layer package has exactly the existing component molecule. -/
theorem definition514ActualComponentOneLayerMolecule_molecule
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ActualComponentOneLayerMolecule M Hprev part).molecule =
      definition514ComponentPart M Hprev part := rfl

private theorem finiteSignedFiberFubini
    {A B : Type*} [Finite A] [Finite B]
    (firstSign secondSign : ℝ) (firstWeight : A → ℝ)
    (secondWeight : B → ℝ) (f : A → B → ℝ) :
    firstSign * (∑' a, firstWeight a *
        (secondSign * ∑' b, secondWeight b * f a b)) =
      (firstSign * secondSign) *
        ∑' pair : A × B,
          firstWeight pair.1 * secondWeight pair.2 * f pair.1 pair.2 := by
  have summable : Summable (fun pair : A × B =>
      firstWeight pair.1 * secondWeight pair.2 * f pair.1 pair.2) :=
    summable_of_hasFiniteSupport (Set.toFinite _)
  rw [summable.tsum_prod]
  simp_rw [← tsum_mul_left]
  apply tsum_congr
  intro first
  apply tsum_congr
  intro second
  ring

variable (ambientLabels : NormalizedLineLabeling M.1.data.incidence) (d : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}

private theorem signedComponentLift_apply
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (realization : Definition57AssociatedTransportRealization d ell
      (definition514ActualComponentOneLayerMolecule M Hprev part) epsilon tau)
    (f : Definition51FullConfiguration d M.1.data.incidence.lineCount → ℝ)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part labels
        realization.signedOperator f z =
      overlapAtomSign (definition514ComponentPart M Hprev part).data *
        ∑' input : ModifiedFlowPreimage realization.flow.dynamics.realization tau.1
            (definition514ReadComponentConfiguration M Hprev ambientLabels d
              part labels z),
          moleculeReductionIndicator realization.flow realization.reducesToM input.1 *
            f (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
              part labels input.1 z) := by
  refine (definition514ComponentLift_apply M Hprev ambientLabels d part labels
    realization.signedOperator f z).trans ?_
  exact realization.signedOperator_eq_sign_mul_modifiedFlowOperator_tau
    (fun localZ => f (definition514ReplaceComponentConfiguration M Hprev
      ambientLabels d part labels localZ z))
    (definition514ReadComponentConfiguration M Hprev ambientLabels d part labels z)

/-- Two distinct actual component lifts, in the displayed order, act on an
arbitrary ambient input by one sum over the exact product of their genuine
raw flow fibers. Both local reduction indicators and overlap signs are kept.
No factorization of the input, additional Fubini premise, or compatibility
with a full ambient realization is assumed. -/
theorem definition514TwoSignedComponentLifts_arbitraryInput
    (first second : Option (Definition514SingleRoot M Hprev))
    (distinct : second ≠ first)
    (firstLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev first).data.incidence)
    (secondLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev second).data.incidence)
    (firstRealization : Definition57AssociatedTransportRealization d ell
      (definition514ActualComponentOneLayerMolecule M Hprev first) epsilon tau)
    (secondRealization : Definition57AssociatedTransportRealization d ell
      (definition514ActualComponentOneLayerMolecule M Hprev second) epsilon tau)
    (f : Definition51FullConfiguration d M.1.data.incidence.lineCount → ℝ)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition57ComposeOperators
        [definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d first
          firstLabels firstRealization.signedOperator,
         definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d second
          secondLabels secondRealization.signedOperator] f z =
      (overlapAtomSign (definition514ComponentPart M Hprev first).data *
        overlapAtomSign (definition514ComponentPart M Hprev second).data) *
      ∑' inputs :
          ModifiedFlowPreimage firstRealization.flow.dynamics.realization tau.1
            (definition514ReadComponentConfiguration M Hprev ambientLabels d
              first firstLabels z) ×
          ModifiedFlowPreimage secondRealization.flow.dynamics.realization tau.1
            (definition514ReadComponentConfiguration M Hprev ambientLabels d
              second secondLabels z),
        moleculeReductionIndicator firstRealization.flow
            firstRealization.reducesToM inputs.1.1 *
          moleculeReductionIndicator secondRealization.flow
            secondRealization.reducesToM inputs.2.1 *
          f (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
            second secondLabels inputs.2.1
            (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
              first firstLabels inputs.1.1 z)) := by
  let firstOutput := definition514ReadComponentConfiguration M Hprev ambientLabels d
    first firstLabels z
  let secondOutput := definition514ReadComponentConfiguration M Hprev ambientLabels d
    second secondLabels z
  let FirstFiber := ModifiedFlowPreimage firstRealization.flow.dynamics.realization
    tau.1 firstOutput
  let SecondFiber := ModifiedFlowPreimage secondRealization.flow.dynamics.realization
    tau.1 secondOutput
  letI : Finite FirstFiber :=
    firstRealization.finite_modifiedFlowPreimage_atTau firstOutput
  letI : Finite SecondFiber :=
    secondRealization.finite_modifiedFlowPreimage_atTau secondOutput
  have second_at_replacement (localZ : Configuration d
      (definition514ComponentPart M Hprev first).data.incidence.lineCount) :
      definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d second
          secondLabels secondRealization.signedOperator f
          (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
            first firstLabels localZ z) =
        overlapAtomSign (definition514ComponentPart M Hprev second).data *
          ∑' input : SecondFiber,
            moleculeReductionIndicator secondRealization.flow
                secondRealization.reducesToM input.1 *
              f (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
                second secondLabels input.1
                (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
                  first firstLabels localZ z)) := by
    rw [signedComponentLift_apply]
    rw [definition514ReadComponentConfiguration_replace_other M Hprev ambientLabels d
      second first distinct secondLabels firstLabels]
  change definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d first
    firstLabels firstRealization.signedOperator
    (definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d second
      secondLabels secondRealization.signedOperator f) z = _
  rw [signedComponentLift_apply]
  simp_rw [second_at_replacement]
  exact finiteSignedFiberFubini
    (overlapAtomSign (definition514ComponentPart M Hprev first).data)
    (overlapAtomSign (definition514ComponentPart M Hprev second).data)
    (fun input : FirstFiber => moleculeReductionIndicator firstRealization.flow
      firstRealization.reducesToM input.1)
    (fun input : SecondFiber => moleculeReductionIndicator secondRealization.flow
      secondRealization.reducesToM input.1)
    (fun firstInput secondInput => f
      (definition514ReplaceComponentConfiguration M Hprev ambientLabels d second
        secondLabels secondInput.1
        (definition514ReplaceComponentConfiguration M Hprev ambientLabels d first
          firstLabels firstInput.1 z)))

/-- The same ordered two-transport Fubini identity on the original normalized
ambient configuration carrier, using precisely the existing component lifts
and the existing full-configuration equivalence. -/
theorem definition514TwoNormalizedSignedComponentLifts_arbitraryInput
    (first second : Option (Definition514SingleRoot M Hprev))
    (distinct : second ≠ first)
    (firstLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev first).data.incidence)
    (secondLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev second).data.incidence)
    (firstRealization : Definition57AssociatedTransportRealization d ell
      (definition514ActualComponentOneLayerMolecule M Hprev first) epsilon tau)
    (secondRealization : Definition57AssociatedTransportRealization d ell
      (definition514ActualComponentOneLayerMolecule M Hprev second) epsilon tau)
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition57ComposeOperators
        [definition514LiftedComponentOperator M Hprev d ambientLabels first
          firstLabels firstRealization.signedOperator,
         definition514LiftedComponentOperator M Hprev d ambientLabels second
          secondLabels secondRealization.signedOperator] f z =
      (overlapAtomSign (definition514ComponentPart M Hprev first).data *
        overlapAtomSign (definition514ComponentPart M Hprev second).data) *
      ∑' inputs :
          ModifiedFlowPreimage firstRealization.flow.dynamics.realization tau.1
            (definition514ComponentConfigurationAt M Hprev d ambientLabels
              first firstLabels z) ×
          ModifiedFlowPreimage secondRealization.flow.dynamics.realization tau.1
            (definition514ComponentConfigurationAt M Hprev d ambientLabels
              second secondLabels z),
        moleculeReductionIndicator firstRealization.flow
            firstRealization.reducesToM inputs.1.1 *
          moleculeReductionIndicator secondRealization.flow
            secondRealization.reducesToM inputs.2.1 *
          f (definition51FullConfigurationEquiv d M.1.data.incidence.lineCount
            (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
              second secondLabels inputs.2.1
              (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
                first firstLabels inputs.1.1
                ((definition51FullConfigurationEquiv d
                  M.1.data.incidence.lineCount).symm z)))) := by
  let coordinate := definition51FullConfigurationEquiv d M.1.data.incidence.lineCount
  let firstOperator := definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d
    first firstLabels firstRealization.signedOperator
  let secondOperator := definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d
    second secondLabels secondRealization.signedOperator
  change (definition57ConjugateLinearOperator coordinate firstOperator).comp
    (definition57ConjugateLinearOperator coordinate secondOperator) f z = _
  rw [← definition57ConjugateLinearOperator_comp]
  have oneBased := definition514TwoSignedComponentLifts_arbitraryInput M Hprev
    ambientLabels d first second distinct firstLabels secondLabels
    firstRealization secondRealization (fun input => f (coordinate input))
    (coordinate.symm z)
  have firstRead := (definition514ReadComponentConfiguration_eq_normalized
    M Hprev ambientLabels d first firstLabels (coordinate.symm z)).trans
      (congrArg (definition514ComponentConfigurationAt M Hprev d ambientLabels
        first firstLabels) (coordinate.apply_symm_apply z))
  have secondRead := (definition514ReadComponentConfiguration_eq_normalized
    M Hprev ambientLabels d second secondLabels (coordinate.symm z)).trans
      (congrArg (definition514ComponentConfigurationAt M Hprev d ambientLabels
        second secondLabels) (coordinate.apply_symm_apply z))
  let evaluate
      (firstOutput : Configuration d
        (definition514ComponentPart M Hprev first).data.incidence.lineCount)
      (secondOutput : Configuration d
        (definition514ComponentPart M Hprev second).data.incidence.lineCount) : ℝ :=
    (overlapAtomSign (definition514ComponentPart M Hprev first).data *
      overlapAtomSign (definition514ComponentPart M Hprev second).data) *
    ∑' inputs :
        ModifiedFlowPreimage firstRealization.flow.dynamics.realization tau.1 firstOutput ×
        ModifiedFlowPreimage secondRealization.flow.dynamics.realization tau.1 secondOutput,
      moleculeReductionIndicator firstRealization.flow firstRealization.reducesToM
          inputs.1.1 *
        moleculeReductionIndicator secondRealization.flow secondRealization.reducesToM
          inputs.2.1 *
        f (coordinate
          (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
            second secondLabels inputs.2.1
            (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
              first firstLabels inputs.1.1 (coordinate.symm z))))
  exact oneBased.trans (congrArg₂ evaluate firstRead secondRead)

end

end Boltzmann.HardSphere
