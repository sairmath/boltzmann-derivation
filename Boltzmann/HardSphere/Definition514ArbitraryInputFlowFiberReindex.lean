module

public import Boltzmann.HardSphere.Definition514ComponentFlowFiberFactorization

/-!
# Arbitrary-input reindexing of the Definition 5.14 flow fiber

The component flow-fiber factorization gives an explicit equivalence from one genuine ambient modified-flow
preimage fiber to the dependent family of the genuine residual/single
component preimage fibers.  This file transports an arbitrary real-valued
input along that equivalence.  Unlike a product-density specialization,
the input here need not factor over components.

The conclusion is one `tsum` reindexed across an exact carrier equivalence.
It neither changes that sum into iterated component operators nor invokes a
Fubini or summability assertion.  In particular, this is not equation (5.14),
equation (5.59), or Proposition 5.16.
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

include hwellDefined

private abbrev c597ComponentFlowFibers
    (time : ℝ≥0)
    (z : Configuration d M.1.data.incidence.lineCount) :=
  (part : Option (Definition514SingleRoot M Hprev)) →
    ModifiedFlowPreimage
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun part ↦ hclosure part base) part)
      time
      (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
        componentLabels z part)

/-- Reindex the genuine ambient flow-fiber sum of an arbitrary input through
the exact dependent family of genuine component fibers.  No factorization of
the input and no convergence or Fubini premise is used. -/
theorem definition514AmbientFlowFiberTsum_eq_componentFamilyTsum
    (time : ℝ≥0)
    (z : Configuration d M.1.data.incidence.lineCount)
    (f : Configuration d M.1.data.incidence.lineCount → ℝ) :
    (∑' input : ModifiedFlowPreimage ambientRealization time z, f input.1) =
      ∑' inputs : c597ComponentFlowFibers M Hprev context ambientLabels
        ambientRealization componentLabels base localContext hclosure time z,
        f ((definition514ComponentConfigurationFamilyEquiv M Hprev
          ambientLabels componentLabels).symm
            (fun part : Option (Definition514SingleRoot M Hprev) ↦
              (inputs part).1)) := by
  let reindex := definition514AmbientFlowPreimageEquivComponentFibers M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      (fun part ↦ hclosure part base) hclosure hwellDefined time z
  let pullback : c597ComponentFlowFibers M Hprev context ambientLabels
      ambientRealization componentLabels base localContext hclosure time z → ℝ :=
    fun inputs ↦ f ((definition514ComponentConfigurationFamilyEquiv M Hprev
      ambientLabels componentLabels).symm
        (fun part : Option (Definition514SingleRoot M Hprev) ↦
          (inputs part).1))
  calc
    (∑' input : ModifiedFlowPreimage ambientRealization time z, f input.1) =
        ∑' input : ModifiedFlowPreimage ambientRealization time z,
          pullback (reindex input) := by
      apply tsum_congr
      intro input
      dsimp only [pullback]
      apply congrArg f
      calc
        input.1 =
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels).symm
            (fun part ↦
              definition514ReadNormalizedComponentConfiguration M Hprev
                ambientLabels part (componentLabels part) input.1) :=
          (definition514ComponentConfigurationFamilyEquiv_symm_read M Hprev
            ambientLabels componentLabels input.1).symm
        _ = (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels).symm
            (fun part ↦ ((reindex input) part).1) := by
          apply congrArg
          funext part
          exact (definition514AmbientFlowPreimageEquivComponentFibers_apply_val
            M Hprev context ambientLabels ambientRealization componentLabels
              base localContext (fun part ↦ hclosure part base) hclosure
                hwellDefined time z input part).symm
    _ = ∑' inputs, pullback inputs := reindex.tsum_eq pullback
    _ = ∑' inputs : c597ComponentFlowFibers M Hprev context ambientLabels
        ambientRealization componentLabels base localContext hclosure time z,
        f ((definition514ComponentConfigurationFamilyEquiv M Hprev
          ambientLabels componentLabels).symm
            (fun part : Option (Definition514SingleRoot M Hprev) ↦
              (inputs part).1)) := rfl

end

end Boltzmann.HardSphere
