module

public import Boltzmann.HardSphere.Definition514OrderedRawComponentTransport
public import Boltzmann.HardSphere.Definition514ActualComponentTransportRealization
public import Boltzmann.HardSphere.Definition514CompleteComponentReplacement
public import Boltzmann.HardSphere.Definition514ArbitraryInputFlowFiberReindex

/-!
# Actual ambient raw transport is the ordered component composition

The genuine ambient modified-flow fiber and the full dependent family of
its actual restriction-selected component fibers are equivalent. The full
paper-order composition of the component raw transports evaluates on that
same family, and its ordered replacements reconstruct the existing ambient
configuration equivalence. Thus the two raw operators agree on every input.

Ambient constant-input raw summability makes every ambient raw fiber finite
and supplies the summability of arbitrary inputs. The same hypothesis fills
the actual component transport realizations. All restriction-closure and
local well-definedness hypotheses remain unchanged. No independent local
flows, convergence assumptions or operator-identity premises are introduced.

The transport is raw: no reduction indicator or overlap sign is inserted.
The truncated and AL-prime multipliers needed for the physical Penrose
operator still require their own separate exact factorization bridges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

/-- Constant-input summability on every raw flow fiber makes the raw
transport summable for every real-valued input, by finiteness of each fiber.
This explicitly uses the stronger whole-fiber condition. -/
theorem definition514RawFlowFiberSummable_of_constantSummable
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (time : ℝ≥0)
    (constantSummable : ModifiedFlowFiberSummable realization time
      (fun _ => (1 : ℝ)))
    (f : Configuration d N → ℝ) :
    ModifiedFlowFiberSummable realization time f := by
  intro output
  letI : Finite (ModifiedFlowPreimage realization time output) :=
    Finite.of_summable_const (b := (1 : ℝ)) zero_lt_one
      (constantSummable output)
  change Summable (fun input : ModifiedFlowPreimage realization time output => f input.1)
  exact Summable.of_finite

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (context : CMoleculePrescriptionContext d M.1.data epsilon layerWidth.1)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (ambientRealization : ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty context ambientLabels))
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : (part : Option (Definition514SingleRoot M Hprev)) →
      CMoleculePrescriptionContext d
        (definition514ComponentPart M Hprev part).data epsilon layerWidth.1)
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)
    (ambientConstantSummable : ModifiedFlowFiberSummable ambientRealization
      layerWidth.1 (fun _ => (1 : ℝ)))

/-- On arbitrary input and the original normalized carrier, the actual
ambient raw modified-flow operator is the exact paper-order composition of
lifts of the actual restriction-selected component raw transports. -/
theorem definition514ActualRawTransport_eq_orderedComponentLifts
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    modifiedFlowOperator ambientRealization layerWidth.1 f
      (definition514RawFlowFiberSummable_of_constantSummable ambientRealization
        layerWidth.1 ambientConstantSummable f) z =
      definition57ComposeOperators
        ((definition514PaperComponentOrder M Hprev).map fun part =>
          definition514LiftedComponentOperator M Hprev d ambientLabels part
            (componentLabels part)
            (definition514ActualComponentTransportRealization M Hprev layerWidth context
              ambientLabels ambientRealization componentLabels base localContext
                hclosure hwellDefined ambientConstantSummable part).transportOperator) f z := by
  let realization := definition514ActualComponentTransportRealization M Hprev
    layerWidth context ambientLabels ambientRealization componentLabels base
      localContext hclosure hwellDefined ambientConstantSummable
  let evaluate
      (outputs : (part : Option (Definition514SingleRoot M Hprev)) →
        Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount) :=
    ∑' inputs : (part : Option (Definition514SingleRoot M Hprev)) →
        ModifiedFlowPreimage (realization part).flow.dynamics.realization layerWidth.1
          (outputs part),
      f ((definition514ComponentConfigurationFamilyEquiv (d := d) M Hprev
        ambientLabels componentLabels).symm (fun part => (inputs part).1))
  have ambient : modifiedFlowOperator ambientRealization layerWidth.1 f
      (definition514RawFlowFiberSummable_of_constantSummable ambientRealization
        layerWidth.1 ambientConstantSummable f) z =
      evaluate (definition514ComponentConfigurationFamilyEquiv M Hprev
        ambientLabels componentLabels z) :=
    definition514AmbientFlowFiberTsum_eq_componentFamilyTsum M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined layerWidth.1 z f
  have localFormula : definition57ComposeOperators
      ((definition514PaperComponentOrder M Hprev).map fun part =>
        definition514LiftedComponentOperator M Hprev d ambientLabels part
          (componentLabels part) (realization part).transportOperator) f z =
      evaluate (fun part => definition514ComponentConfigurationAt M Hprev d
        ambientLabels part (componentLabels part) z) := by
    refine (definition514PaperNormalizedRawComponentLifts_arbitraryInput M Hprev
      ambientLabels d componentLabels realization f z).trans ?_
    apply tsum_congr
    intro inputs
    rw [definition514PaperComponentReplacement_eq_familyReconstruction M Hprev
      ambientLabels d componentLabels (fun part => (inputs part).1)]
  have readers :
      definition514ComponentConfigurationFamilyEquiv (d := d) M Hprev
        ambientLabels componentLabels z =
      fun part => definition514ComponentConfigurationAt M Hprev d ambientLabels
        part (componentLabels part) z := by
    funext part
    refine (congrFun (definition514ComponentConfigurationFamilyEquiv_eq_read
      M Hprev ambientLabels componentLabels z) part).trans ?_
    exact (definition514ReadComponentConfiguration_eq_normalized M Hprev
      ambientLabels d part (componentLabels part)
        ((definition51FullConfigurationEquiv d M.1.data.incidence.lineCount).symm z)).trans
      (congrArg (definition514ComponentConfigurationAt M Hprev d ambientLabels
        part (componentLabels part))
        ((definition51FullConfigurationEquiv d M.1.data.incidence.lineCount).apply_symm_apply z))
  exact ambient.trans ((congrArg evaluate readers).trans localFormula.symm)

end

end Boltzmann.HardSphere
