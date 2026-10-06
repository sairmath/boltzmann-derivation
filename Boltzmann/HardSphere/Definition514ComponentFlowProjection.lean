module

public import Boltzmann.HardSphere.Definition514ComponentFlowComplementIndependence

/-!
# Exact projection of the ambient flow to one component

The component insertion map has an exact left inverse on the selected component.
Here the matching zero-based component reader is exposed, its left and right
inverse laws are proved through the actual one-based coordinate-slice
representation, and the local flow formula from reduction-restriction closure is rewritten as a commuting
projection square for one genuine ambient input.

The semantic reduction-restriction premise remains explicit.  The result is
one-component flow covariance at the same input; it is not yet a simultaneous
product-flow or fiber-product theorem, equation (5.59), or Proposition 5.16.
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

/-- Read the selected actual component from a zero-based normalized ambient
configuration through the literal one-based coordinate-slice bridge. -/
def definition514ReadNormalizedComponentConfiguration
    (z : Configuration d M.1.data.incidence.lineCount) :
    Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount :=
  definition514ReadComponentConfiguration M Hprev ambientLabels d part
    componentLabels
    ((definition51FullConfigurationEquiv d M.1.data.incidence.lineCount).symm z)

/-- The normalized reader is exactly the trajectory-relative direct component-index
projection, not merely an equicardinal representation. -/
theorem definition514ReadNormalizedComponentConfiguration_eq_projectedInitial
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels part
        componentLabels z =
      definition514ProjectedInitialConfiguration M Hprev ambientLabels part
        componentLabels z :=
  rfl

/-- Reading after insertion returns the supplied local configuration. -/
theorem definition514ReadNormalizedComponentConfiguration_extend
    (base : Configuration d M.1.data.incidence.lineCount)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels part
        componentLabels
        (definition514ExtendComponentConfiguration M Hprev ambientLabels part
          componentLabels base localZ) =
      localZ := by
  rw [definition514ReadNormalizedComponentConfiguration_eq_projectedInitial]
  exact definition514ProjectedInitialConfiguration_extend M Hprev ambientLabels
    part componentLabels base localZ

/-- Inserting the component already read from an ambient configuration restores
that complete ambient configuration. -/
theorem definition514ExtendComponentConfiguration_read
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition514ExtendComponentConfiguration M Hprev ambientLabels part
        componentLabels z
        (definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
          part componentLabels z) =
      z := by
  unfold definition514ExtendComponentConfiguration
  unfold definition514ReadNormalizedComponentConfiguration
  rw [definition514ReplaceComponentConfiguration_read]
  exact (definition51FullConfigurationEquiv d
    M.1.data.incidence.lineCount).apply_symm_apply z

/-- At an ambient input whose restriction closure is supplied, the genuine
local flow commutes exactly with the actual component projection. -/
theorem definition514ComponentRealization_flowMap_projection
    (z : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hclosure : Definition514ComponentReductionClosedUnderRestriction M Hprev
      context ambientLabels ambientRealization part componentLabels z
        localContext)
    (time : ℝ≥0) :
    modifiedFlowMap
        (definition514ComponentRealizationOfReductionRestrictionClosure M Hprev
          context ambientLabels ambientRealization part componentLabels z
            localContext hclosure) time
        (definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
          part componentLabels z) =
      definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
        part componentLabels (modifiedFlowMap ambientRealization time z) := by
  rw [definition514ComponentRealizationOfReductionRestrictionClosure_flowMap]
  rw [definition514ExtendComponentConfiguration_read]
  rfl

end

end Boltzmann.HardSphere
