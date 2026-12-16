module

public import Boltzmann.HardSphere.PartialToMoleculeOperatorBridge
public import Boltzmann.HardSphere.RootedPenroseEquation528Equation510Bridge

/-!
# Molecule-prescribed regular bridge for equation (5.28)

The regular retained regrouping has first been proved for the common-carrier
Definition-5.1 partial-flow factors.  Lemma 5.6 identifies each such factor
with its Definition-3.17 molecule-prescribed counterpart only after
multiplication by the corresponding truncated molecule indicator.

This file applies that support-restricted equality componentwise to an
arbitrary ordered list, and then to the full and discarded lists in the
regular equation-(5.28) regrouping.  The list-level lemmas remain generic in
an explicitly supplied prescription predicate.  The final theorem is
specialized to the extension-invariant strengthening of
`definition317MoleculePrescriptionPredicate` for every component and
therefore displays the discarded factors as semantically certified
Definition-3.17 localized operators
`S_{M_j} o 1_{M_j}^{Lambda,Gamma}`.
The separately supplied retained associated dynamics is certified against
the corresponding extension-invariant general-molecule predicate, since the
retained molecule may still contain O-atoms and is not necessarily a
C-molecule.

Universal summability for both kinds of flow remains explicit.  The theorem
still uses the boundary-certified refinement of the equation-(5.10)
`1_prec` factor, is restricted to the regular family, and does not prove the
initial equality from `S_{M_F} o 1_{M_F}^{Lambda,Gamma}` or an error-family
analogue.  The retained transport is the separately certified associated
transport on its exact ambient carrier.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## Ordered molecule-prescribed localized component factors -/

/-- The molecule-prescribed localized factor attached to one paper-style
one-based component label. -/
def definition56MoleculePrescribedLocalizedOperatorAtComponentLabel
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed)
    (index : Definition55ComponentLabel k) (time : ℝ≥0)
    (summable : Definition55FlowUniversallySummable
      (definition56ExtendedMoleculePrescribedComponentFlowMapAtComponentLabel
        prescribed index time)) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  (definition56MoleculePrescribedComponentTransportOperatorAtComponentLabel
      prescribed index time summable).comp
    (definition57MultiplicationOperator
      (definition53TruncatedMoleculeIndicator truncated
        (family.component index)))

/-- Map an ordered component-label list to its molecule-prescribed localized
operators without changing the order. -/
def definition56MoleculePrescribedLocalizedOperators
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed)
    (time : ℝ≥0)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition56ExtendedMoleculePrescribedComponentFlowMapAtComponentLabel
          prescribed index time))
    (indices : List (Definition55ComponentLabel k)) :
    List (Definition57LinearOperator
      (Definition51FullConfiguration d N)) :=
  indices.map fun index ↦
    definition56MoleculePrescribedLocalizedOperatorAtComponentLabel
      truncated prescribed index time (summable index)

@[simp]
theorem definition56MoleculePrescribedLocalizedOperators_append
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed)
    (time : ℝ≥0)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition56ExtendedMoleculePrescribedComponentFlowMapAtComponentLabel
          prescribed index time))
    (first second : List (Definition55ComponentLabel k)) :
    definition56MoleculePrescribedLocalizedOperators
        truncated prescribed time summable (first ++ second) =
      definition56MoleculePrescribedLocalizedOperators
          truncated prescribed time summable first ++
        definition56MoleculePrescribedLocalizedOperators
          truncated prescribed time summable second := by
  exact List.map_append

/-- Lemma 5.6 replaces every Definition-5.1 localized factor in an ordered
component list by the corresponding molecule-prescribed localized factor.
No permutation or bare-flow equality is used. -/
theorem definition510ComponentLocalizedOperators_eq_moleculePrescribed
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {base : Definition55FullOneLayerCMolecule N ell}
    {components : Definition55IndexedComponentFamily (k := k)
      IsComponent base}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) components}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily components IsPrescribed}
    (flowBridge : Definition56PartialToMoleculeFlowBridge
      truncated components prescribed)
    (partialSummable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap truncated.partialDynamics
          (components.component index).particleSet tau))
    (prescribedSummable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition56ExtendedMoleculePrescribedComponentFlowMapAtComponentLabel
          prescribed index tau))
    (indices : List (Definition55ComponentLabel k)) :
    let localized := definition510IndexedComponentTruncatedIndicatorFamily
      base components truncated partialSummable
    localized.operators indices =
      definition56MoleculePrescribedLocalizedOperators
        truncated prescribed tau prescribedSummable indices := by
  dsimp only
  unfold Definition51LocalizedPartialFlowComponentFamily.operators
    definition56MoleculePrescribedLocalizedOperators
  apply List.map_congr_left
  intro index _
  exact definition56PartialToMoleculeLocalizedOperator_eq_atComponentLabel
    flowBridge index tau (by simp)
      (partialSummable index) (prescribedSummable index)

/-! ## Regular equation-(5.28) regrouping with prescribed factors -/

/-- The regular retained-regrouping step with every displayed component
factor interpreted as the Definition-3.17 molecule-prescribed operator
`S_{M_j} o 1_{M_j}^{Lambda,Gamma}`.

This is the last-line regular-family content of equation (5.28), conditional
on a general-molecule Definition-3.17 certificate for the retained
associated dynamics, a C-molecule Definition-3.17 context for every exact
singleton component, the exact carrier bridge, the Lemma-5.6 flow bridge,
and the displayed analytic witnesses.  Existence and soundness of the
oracle-bearing prescription contexts remain explicit boundary data. -/
theorem definition510Equation528_regularDefinition317Regrouping
    {N ell k s Lambda Gamma d : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (two_le_Lambda : 2 ≤ Lambda)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (partialSummable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap
          realization.truncated.partialDynamics
          (components.component index).particleSet tau.1))
    (twoOrderWitness : ∀ first second : Definition55ComponentLabel k,
      first ≠ second →
        Definition51PartialFlowTwoOrderWitness
          realization.truncated.partialDynamics tau.1
          (components.component first).particleSet
          (components.component second).particleSet)
    (carrierBridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization partialSummable)
    (retainedContext : GeneralMoleculePrescriptionContext d
      realization.retained.molecule.data epsilon tau.1)
    (_retainedDefinition317 :
      definition317ExtensionInvariantGeneralMoleculePrescriptionPredicate
        retainedContext realization.associated.flow.dynamics)
    (contexts : Definition56Definition317ComponentContexts
      (d := d) (epsilon := epsilon) components tau.1)
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily components
        (definition56Definition317ExtensionInvariantComponentPrescriptionPredicates
          contexts))
    (flowBridge : Definition56PartialToMoleculeFlowBridge
      realization.truncated components prescribed)
    (prescribedSummable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition56ExtendedMoleculePrescribedComponentFlowMapAtComponentLabel
          prescribed index tau.1)) :
    (definition57ComposeOperators
        (definition56MoleculePrescribedLocalizedOperators
          realization.truncated prescribed tau.1 prescribedSummable
            (definition510FullComponentLabelList k))).comp
        (definition57MultiplicationOperator
          carrierBridge.selectedForestMiddleMultiplier) =
      realization.transportOnPhase.comp
        ((definition57MultiplicationOperator
          realization.truncatedIndicator).comp
          (definition57ComposeOperators
            (definition56MoleculePrescribedLocalizedOperators
              realization.truncated prescribed tau.1 prescribedSummable
                (definition510DiscardedComponentLabelList
                  base s_le_N components F)))) := by
  have hfull :=
    definition510ComponentLocalizedOperators_eq_moleculePrescribed
      flowBridge partialSummable prescribedSummable
        (definition510FullComponentLabelList k)
  have hdiscarded :=
    definition510ComponentLocalizedOperators_eq_moleculePrescribed
      flowBridge partialSummable prescribedSummable
        (definition510DiscardedComponentLabelList
          base s_le_N components F)
  rw [← hfull, ← hdiscarded]
  exact definition510Equation528_regularRetainedRegrouping_atEquation510Bridge
    base s_le_N components F two_le_Lambda epsilon tau realization
      partialSummable twoOrderWitness carrierBridge

end

end Boltzmann.HardSphere
