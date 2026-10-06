module

public import Boltzmann.HardSphere.Definition514ActualComponentTransportRealization
public import Boltzmann.HardSphere.Definition514OrderedComponentTransportComposition
public import Boltzmann.HardSphere.Definition514ArbitraryInputAssociatedFiberProduct
public import Boltzmann.HardSphere.Definition514CompleteComponentReplacement

/-!
# Actual ambient associated transport is the ordered component composition

The ambient and local transports here are the literal context-derived
prescribed flows, with the existing labeled associated-reduction predicate.
On arbitrary input, their exact fiber formulas agree: the paper list visits
every component once, its scalar product is the full finite product, and its
sequential block replacements are the existing full reconstruction.

The associated duration, both configuration charts, overlap signs and all
reduction indicators are preserved. Semantic restriction closure, local
well-definedness and ambient constant-input raw summability remain explicit.
No separate operator-identity, indicator-factorization or input-separability
assumption is introduced. This is an associated-transport identity, not the
Penrose equation (5.59): the truncated and AL-prime multipliers and their
physical realization still require their own exact bridges.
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

private theorem actualAmbientDuration (layerWidth : PositiveLayerWidth) :
    associatedTransportTime M.1.data layerWidth.1 = layerWidth.1 := by
  simp [associatedTransportTime, associatedLayerCount,
    M.2.1.2.1.1, M.2.1.2.1.2]

private theorem paperProduct (weight : Option (Definition514SingleRoot M Hprev) → ℝ) :
    ((definition514PaperComponentOrder M Hprev).map weight).prod =
      ∏ part, weight part := by
  have complete : (definition514PaperComponentOrder M Hprev).toFinset = Finset.univ := by
    ext part
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact (definition514PaperComponentOrder_spec M Hprev).2.2.1 part
  exact (List.prod_toFinset weight
    (definition514PaperComponentOrder_spec M Hprev).1).symm.trans
      (congrArg (fun parts => parts.prod weight) complete)

variable {d : ℕ} {epsilon : ℝ}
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

/-- On every original normalized configuration and arbitrary input, the
actual signed ambient labeled-associated transport is the complete paper-
order composition of lifts of its actual restriction-selected component
transports. Every semantic and analytic hypothesis is retained explicitly. -/
theorem definition514ActualLabeledAssociatedTransport_eq_orderedComponentLifts
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    associatedTransportOperator
      (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
        ambientRealization)
      (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
        epsilon layerWidth ambientLabels) layerWidth f
      (definition514LabeledAssociatedAmbientTransportSummable_of_ambientConstantSummable
        M layerWidth context ambientLabels ambientRealization
          (by rw [actualAmbientDuration M layerWidth]; exact ambientConstantSummable) f) z =
      definition57ComposeOperators
        ((definition514PaperComponentOrder M Hprev).map fun part =>
          definition514LiftedComponentOperator M Hprev d ambientLabels part
            (componentLabels part)
            (definition514ActualComponentTransportRealization M Hprev layerWidth context
              ambientLabels ambientRealization componentLabels base localContext
                hclosure hwellDefined ambientConstantSummable part).signedOperator) f z := by
  let realization := definition514ActualComponentTransportRealization M Hprev
    layerWidth context ambientLabels ambientRealization componentLabels base
      localContext hclosure hwellDefined ambientConstantSummable
  let evaluate (time : ℝ≥0)
      (outputs : (part : Option (Definition514SingleRoot M Hprev)) →
        Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount) :=
    ∑' inputs : (part : Option (Definition514SingleRoot M Hprev)) →
        ModifiedFlowPreimage (realization part).flow.dynamics.realization time
          (outputs part),
      (∏ part, overlapAtomSign (definition514ComponentPart M Hprev part).data *
        moleculeReductionIndicator (realization part).flow
          (realization part).reducesToM (inputs part).1) *
        f ((definition514ComponentConfigurationFamilyEquiv (d := d) M Hprev
          ambientLabels componentLabels).symm (fun part => (inputs part).1))
  have ambient : associatedTransportOperator
      (definition514AmbientCertifiedPrescribedFlow M context ambientLabels ambientRealization)
      (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
        epsilon layerWidth ambientLabels) layerWidth f
      (definition514LabeledAssociatedAmbientTransportSummable_of_ambientConstantSummable
        M layerWidth context ambientLabels ambientRealization
          (by rw [actualAmbientDuration M layerWidth]; exact ambientConstantSummable) f) z =
      evaluate (associatedTransportTime M.1.data layerWidth.1)
        (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels z) :=
    definition514LabeledAssociatedTransport_eq_arbitraryInputComponentFiberTsum
      M Hprev layerWidth context ambientLabels ambientRealization componentLabels
        base localContext hclosure hwellDefined
          (by rw [actualAmbientDuration M layerWidth]; exact ambientConstantSummable) f z
  have localFormula : definition57ComposeOperators
      ((definition514PaperComponentOrder M Hprev).map fun part =>
        definition514LiftedComponentOperator M Hprev d ambientLabels part
          (componentLabels part) (realization part).signedOperator) f z =
      evaluate layerWidth.1 (fun part => definition514ComponentConfigurationAt
        M Hprev d ambientLabels part (componentLabels part) z) := by
    refine (definition514PaperNormalizedSignedComponentLifts_arbitraryInput
      M Hprev ambientLabels d componentLabels realization f z).trans ?_
    apply tsum_congr
    intro inputs
    rw [paperProduct M Hprev]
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
  exact ambient.trans ((congrArg₂ evaluate (actualAmbientDuration M layerWidth)
    readers).trans localFormula.symm)

end

end Boltzmann.HardSphere
