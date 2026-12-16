module

public import Boltzmann.HardSphere.Definition514ComponentOracleViewLocality

/-!
# Semantic reduction restriction as the exact component-flow frontier

The oracle-view locality construction needs equality between the selected local reduction view and the literal
restriction of the selected ambient view.  The oracle interface already
provides uniqueness for its own relation.  Hence it is enough to prove the
source-shaped semantic statement that the restricted ambient view is accepted
by the local reduction relation on the projected history.

This file makes that closure condition explicit and derives the selected-view
identity, the genuine total component realization, and its projected-flow
formula.  The closure condition itself is not derivable from the current
abstract oracle: its relation has no semantic soundness/completeness theorem.
This is therefore the exact unresolved Remark-3.9 boundary, not an assumption
silently advertised as equation (5.59) or Proposition 5.16.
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

/-- On every projected certificate history, the local semantic reduction
relation accepts the literal component restriction of the selected ambient
view. -/
def Definition514ComponentReductionClosedUnderRestriction
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau) : Prop :=
  ∀ (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (time : ℝ≥0),
    let ambientZ := definition514ExtendComponentConfiguration M Hprev
      ambientLabels part componentLabels base localZ
    let ambientCertificate := ambientRealization.certificate ambientZ
    let projected := definition514ExtendedProjectedCertificate M Hprev context
      ambientLabels ambientRealization part componentLabels base localZ
    localContext.reductionOracle.reduces time (projected.history time)
      (definition514RestrictPrefixReductionView M Hprev part
        (context.reductionOracle.view time (ambientCertificate.history time)))

/-- Internal uniqueness of the local oracle turns semantic restriction
closure into the exact selected-view equality required by component oracle-view locality. -/
theorem definition514ComponentReductionClosedUnderRestriction_implies_viewRestriction
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hclosure : Definition514ComponentReductionClosedUnderRestriction M Hprev
      context ambientLabels ambientRealization part componentLabels base
        localContext) :
    Definition514ComponentOracleViewRestriction M Hprev context ambientLabels
      ambientRealization part componentLabels base localContext := by
  intro localZ time
  let ambientZ := definition514ExtendComponentConfiguration M Hprev
    ambientLabels part componentLabels base localZ
  let ambientCertificate := ambientRealization.certificate ambientZ
  let projected := definition514ExtendedProjectedCertificate M Hprev context
    ambientLabels ambientRealization part componentLabels base localZ
  exact (localContext.reductionOracle.view_unique time
    (projected.history time)
    (definition514RestrictPrefixReductionView M Hprev part
      (context.reductionOracle.view time (ambientCertificate.history time)))
    (hclosure localZ time)).symm

/-- Restriction closure therefore supplies a genuine total realization of
the supplied local molecule-prescribed dynamics. -/
def definition514ComponentRealizationOfReductionRestrictionClosure
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hclosure : Definition514ComponentReductionClosedUnderRestriction M Hprev
      context ambientLabels ambientRealization part componentLabels base
        localContext) :
    ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty localContext componentLabels) :=
  definition514ComponentRealizationOfOracleViewRestriction M Hprev context
    ambientLabels ambientRealization part componentLabels base localContext
      (definition514ComponentReductionClosedUnderRestriction_implies_viewRestriction
        M Hprev context ambientLabels ambientRealization part componentLabels
          base localContext hclosure)

/-- The resulting genuine local flow is the exact projected ambient flow for
every time and local input. -/
theorem definition514ComponentRealizationOfReductionRestrictionClosure_flowMap
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hclosure : Definition514ComponentReductionClosedUnderRestriction M Hprev
      context ambientLabels ambientRealization part componentLabels base
        localContext)
    (time : ℝ≥0)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    modifiedFlowMap
        (definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
          context ambientLabels ambientRealization part componentLabels base
            localContext hclosure) time localZ =
      definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels
        (ambientRealization.certificate
          (definition514ExtendComponentConfiguration M Hprev ambientLabels part
            componentLabels base localZ)).trajectory time :=
  rfl

end

end Boltzmann.HardSphere
