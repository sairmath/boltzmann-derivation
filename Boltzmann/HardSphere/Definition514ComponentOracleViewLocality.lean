module

public import Boltzmann.HardSphere.Definition514HistoryLocalComponentRealization

/-!
# Reduction-view locality sufficient for a genuine component flow

The history-local realization module exposes an exact on-history Boolean-agreement premise.  This file lowers
that premise to the underlying unresolved object that actually controls the
Definition-3.17 Boolean: the selected prefix-reduction view.

For every local input inserted with a fixed ambient complement, require the
local oracle's view on the projected certificate history to be the literal
canonical component restriction of the ambient oracle's view on the ambient certificate
history.  The proved restricted-gate theorem then supplies the required
Boolean agreement, hence a genuine total component realization and an exact
projected-flow identity.

The view-restriction premise remains explicit.  The present abstract oracle
interface has no semantic theorem from which it can be derived.  Thus this
file identifies a sharper source-facing obstruction; it does not assert
unconditional component locality, equation (5.59), or Proposition 5.16.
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

/-- The local prefix-reduction oracle selects exactly the restriction of the
ambient selected view on every physically projected certificate history
obtained by varying this component and freezing the supplied complement. -/
def Definition514ComponentOracleViewRestriction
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
    localContext.reductionOracle.view time (projected.history time) =
      definition514RestrictPrefixReductionView M Hprev part
        (context.reductionOracle.view time (ambientCertificate.history time))

/-- Exact restriction of selected oracle views implies the minimal on-history
Boolean agreement required by the genuine realization construction. -/
theorem definition514ComponentOracleViewRestriction_implies_propertyAgreement
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hview : Definition514ComponentOracleViewRestriction M Hprev context
      ambientLabels ambientRealization part componentLabels base localContext) :
    Definition514ProjectedCertificatesAgreeWithLocalProperty M Hprev context
      ambientLabels ambientRealization part componentLabels base
        localContext := by
  intro localZ time pair
  let ambientZ := definition514ExtendComponentConfiguration M Hprev
    ambientLabels part componentLabels base localZ
  let ambientCertificate := ambientRealization.certificate ambientZ
  let projected := definition514ExtendedProjectedCertificate M Hprev context
    ambientLabels ambientRealization part componentLabels base localZ
  change definition514ProjectedGoverningProperty M Hprev context ambientLabels
      ambientZ ambientCertificate part componentLabels time
        (projected.history time) pair =
    moleculePrescribedGoverningProperty localContext componentLabels time
      (projected.history time) pair
  have hrelative := congrFun (congrFun (congrFun
    (definition514TrajectoryRelativeComponentGoverningProperty_eq M Hprev
      context ambientLabels ambientZ ambientCertificate part componentLabels)
      time) (projected.history time)) pair
  calc
    definition514ProjectedGoverningProperty M Hprev context ambientLabels
        ambientZ ambientCertificate part componentLabels time
          (projected.history time) pair =
      moleculePrescribedGoverningProperty
          (definition514TrajectoryRelativeComponentContext M Hprev context
            ambientLabels ambientZ ambientCertificate part)
          componentLabels time (projected.history time) pair := hrelative.symm
    _ = moleculePrescribedGoverningProperty localContext componentLabels time
          (projected.history time) pair := by
      unfold moleculePrescribedGoverningProperty
      rw [hview localZ time]
      rfl

/-- The reduction-view compatibility boundary is sufficient to build a
genuine total realization of the supplied local molecule-prescribed rule. -/
def definition514ComponentRealizationOfOracleViewRestriction
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hview : Definition514ComponentOracleViewRestriction M Hprev context
      ambientLabels ambientRealization part componentLabels base localContext) :
    ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty localContext componentLabels) :=
  definition514HistoryLocalComponentRealization M Hprev context ambientLabels
    ambientRealization part componentLabels base localContext
      (definition514ComponentOracleViewRestriction_implies_propertyAgreement M
        Hprev context ambientLabels ambientRealization part componentLabels base
          localContext hview)

/-- The resulting local flow is exactly the projected ambient flow for every
time and local input. -/
theorem definition514ComponentRealizationOfOracleViewRestriction_flowMap
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hview : Definition514ComponentOracleViewRestriction M Hprev context
      ambientLabels ambientRealization part componentLabels base localContext)
    (time : ℝ≥0)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    modifiedFlowMap
        (definition514ComponentRealizationOfOracleViewRestriction M Hprev context
          ambientLabels ambientRealization part componentLabels base localContext
            hview) time localZ =
      definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels
        (ambientRealization.certificate
          (definition514ExtendComponentConfiguration M Hprev ambientLabels part
            componentLabels base localZ)).trajectory time :=
  rfl

end

end Boltzmann.HardSphere
