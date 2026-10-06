module

public import Boltzmann.HardSphere.Definition514ComponentReductionRestrictionClosure

/-!
# Complement independence from exact local well-definedness

The reduction-restriction closure module builds one genuine local realization after freezing an arbitrary ambient
complement, provided semantic reduction is closed under the actual component
restriction.  Two such choices need not be definitionally equal.  Remark
3.16's exact pointwise well-definedness predicate supplies precisely the
missing uniqueness: both projected certificates have the same local initial
configuration and the same local molecule-prescribed governing property.

This file proves equality of their trajectories, realizations, and flow maps.
Both restriction-closure hypotheses and local pointwise well-definedness stay
explicit.  No existence or uniqueness theorem is inferred from the abstract
oracle, and no equation (5.59) or Proposition 5.16 is claimed.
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
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hwellDefined : ∀ localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty localContext componentLabels)
          localZ)

include hwellDefined

/-- Projected certificates obtained from two frozen complements have the same
trajectory once both restriction-closure facts and exact local uniqueness are
supplied. -/
theorem definition514ComponentRealization_trajectory_independent_of_complement
    (firstBase secondBase : Configuration d M.1.data.incidence.lineCount)
    (firstClosure : Definition514ComponentReductionClosedUnderRestriction M
      Hprev context ambientLabels ambientRealization part componentLabels
        firstBase localContext)
    (secondClosure : Definition514ComponentReductionClosedUnderRestriction M
      Hprev context ambientLabels ambientRealization part componentLabels
        secondBase localContext)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    ((definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
      context ambientLabels ambientRealization part componentLabels firstBase
        localContext firstClosure).certificate localZ).trajectory =
      ((definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
        context ambientLabels ambientRealization part componentLabels secondBase
          localContext secondClosure).certificate localZ).trajectory := by
  obtain ⟨selected, unique⟩ := hwellDefined localZ
  exact (unique
    ((definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
      context ambientLabels ambientRealization part componentLabels firstBase
        localContext firstClosure).certificate localZ)).trans
    (unique
      ((definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
        context ambientLabels ambientRealization part componentLabels secondBase
          localContext secondClosure).certificate localZ)).symm

/-- The complete selected local realizations are independent of the frozen
ambient complement under the same exact hypotheses. -/
theorem definition514ComponentRealization_independent_of_complement
    (firstBase secondBase : Configuration d M.1.data.incidence.lineCount)
    (firstClosure : Definition514ComponentReductionClosedUnderRestriction M
      Hprev context ambientLabels ambientRealization part componentLabels
        firstBase localContext)
    (secondClosure : Definition514ComponentReductionClosedUnderRestriction M
      Hprev context ambientLabels ambientRealization part componentLabels
        secondBase localContext) :
    definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
        context ambientLabels ambientRealization part componentLabels firstBase
          localContext firstClosure =
      definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
        context ambientLabels ambientRealization part componentLabels secondBase
          localContext secondClosure := by
  apply ModifiedDynamicsRealization.ext
  intro localZ
  exact definition514ComponentRealization_trajectory_independent_of_complement
    M Hprev context ambientLabels ambientRealization part componentLabels
      localContext hwellDefined firstBase secondBase firstClosure secondClosure
        localZ

/-- Pointwise flow-map independence is the immediate operational form used by
later component-product arguments. -/
theorem definition514ComponentFlowMap_independent_of_complement
    (firstBase secondBase : Configuration d M.1.data.incidence.lineCount)
    (firstClosure : Definition514ComponentReductionClosedUnderRestriction M
      Hprev context ambientLabels ambientRealization part componentLabels
        firstBase localContext)
    (secondClosure : Definition514ComponentReductionClosedUnderRestriction M
      Hprev context ambientLabels ambientRealization part componentLabels
        secondBase localContext)
    (time : ℝ≥0)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    modifiedFlowMap
        (definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
          context ambientLabels ambientRealization part componentLabels firstBase
            localContext firstClosure) time localZ =
      modifiedFlowMap
        (definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
          context ambientLabels ambientRealization part componentLabels secondBase
            localContext secondClosure) time localZ := by
  rw [definition514ComponentRealization_independent_of_complement M Hprev
    context ambientLabels ambientRealization part componentLabels localContext
      hwellDefined firstBase secondBase firstClosure secondClosure]

end

end Boltzmann.HardSphere
