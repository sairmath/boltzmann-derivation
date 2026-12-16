module

public import Boltzmann.Molecule.ActualSameSideTwoNativeSource
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# Literal original input through an actual same-side elementary-two O node

THIS co-singleton fixed output is elementary two with both fixed ends on
the actual bottom or actual top. Consume its original-source theorem on
the original equation-(7.8) input, full real-time zero extension and arbitrary
measurable original event. The complete recovered original state, both
literal epsilon factors, all empty free components and signed clocks remain.
The geometry is chosen before dimension, epsilon and all literal inputs.
No event descent, source matching, kernel-mass or fixed-child normalization
premise is supplied. This is one actual node, not full remaining-word coverage.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralSameSideTwoNative

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral MoleculeData.GeneralCutOutputNormalization
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery ReviewerP814MixedTwoNativeInsertion
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open ActualSameSideTwoNativeSource
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "B" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S false)

/-- The actual literal Q_M indicator consumes the same-side elementary-two
node at its genuine copied boundary. Honest bottom/top geometry is retained,
and the SAME family/lift/side precede all original analytic parameters. -/
theorem exists_literal_indicator_eq_native_fixed
    (hfull : source.IsFull) (shape : (B).PieceIsTwo Finset.univ Finset.univ)
    (sameSide : (∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ (B).IsBottomEnd edge) ∨
      (∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ (B).IsTopEnd edge))
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (A).Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (A).Definition73AtomBranchPresentationFamily) :
    ∃ (atom : (B).Atom) (pB : (B).Definition73AtomBranchPresentationFamily)
      (pSource : source.incidence.Definition73AtomBranchPresentationFamily) (side : Side),
      (B).atomCount = 1 ∧ (B).atomKind atom = .O ∧
      generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed S false
        (generalCutOriginalBranchPresentationFamily deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S pSource) atom = pB atom ∧
      (∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
        match side with
        | .bottom => (B).IsBottomEnd edge
        | .top => (B).IsTopEnd edge) ∧
      ∀ (d : ℕ) (lowest : 1 ≤ source.layers.bounds.ellLo)
        (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
        (fA : ApproximateOneParticleDensity d) (epsilon : ℝ), 0 < epsilon →
        ∀ (initialLinks : AdmissibleInitialLinkFactor (d := d)
          deletion.sourceWellFormed labels epsilon)
        (event : Set (Definition73RealAssociatedVariables d source.incidence)),
        MeasurableSet event →
        let originalQ := event.indicator (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input))
        let wfB := generalCutOutputData_wellFormed source deletion.sourceWellFormed S false
        let scheduleB := wfB.parentAcyclic.definition73AtomLinearization
        let copied := fun state : Definition73AllEdgeRealAssociatedVariables d A =>
          generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
            (generalCutAnchoredParameters source deletion.sourceWellFormed S d
              (full_original_fixed source hfull d)
              (definition73RestrictStarPhase d A state.1, state.2))
        schedule.definition73FullRegularAssociatedLIntegral hfull
            deletion.sourceWellFormed.linePathWellFormed presentations epsilon originalQ =
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d A epsilon) *
            (∫⁻ freeState,
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d B epsilon) *
                (∫⁻ fixedState,
                  originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                    hfull).symm (recoverOriginalCutPair source
                      deletion.sourceWellFormed S d (freeState, fixedState)))
                  ∂(match side with
                    | .bottom => retainedFixedBottomKernel scheduleB pB epsilon
                        (fun edge : FixedBottomEdge B =>
                          copied freeState ⟨edge.1.val, edge.property⟩)
                    | .top => retainedFixedTopKernel scheduleB wfB.linePathWellFormed pB epsilon
                        (fun edge : FixedTopEdge B =>
                          copied freeState ⟨edge.1.val, edge.property⟩)))
              ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon) := by
  obtain ⟨atom, pB, pSource, side, one, kind, lift, fixedShape, sourceLaw⟩ :=
    exists_original_eq_free_native deletion hfull shape sameSide schedule targetSchedule
      scheduleA presentations targetPresentations pA
  refine ⟨atom, pB, pSource, side, one, kind, lift, fixedShape, ?_⟩
  intro d lowest labels tau fA epsilon he initialLinks event hevent originalQ wfB scheduleB copied
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
  let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
    originalQ (chart.symm state)
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ :=
    originalMeasurable.comp chart.symm.measurable
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull
          deletion.sourceWellFormed.linePathWellFormed presentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge hfull
      deletion.sourceWellFormed.linePathWellFormed presentations epsilon,
      lintegral_map allEdgeMeasurable chart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (chart.symm_apply_apply input).symm
  let native := fun freeState : Definition73AllEdgeRealAssociatedVariables d A =>
    match side with
    | .bottom => retainedFixedBottomKernel scheduleB pB epsilon
        (fun edge : FixedBottomEdge B => copied freeState ⟨edge.1.val, edge.property⟩)
    | .top => retainedFixedTopKernel scheduleB wfB.linePathWellFormed pB epsilon
        (fun edge : FixedTopEdge B => copied freeState ⟨edge.1.val, edge.property⟩)
  let inner := fun freeState : Definition73AllEdgeRealAssociatedVariables d A =>
    ∫⁻ fixedState, allEdgeQ (recoverOriginalCutPair source deletion.sourceWellFormed
      S d (freeState, fixedState)) ∂native freeState
  have actual :
      (∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ freeState, inner freeState
        ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
    cases side <;> exact sourceLaw d epsilon allEdgeQ allEdgeMeasurable
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d A epsilon :=
    zpow_nonneg he.le _
  have factors :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d A epsilon) *
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d B epsilon) := by
    rw [← generalCutOutput_associatedEpsilonFactor_mul source deletion.sourceWellFormed
      S d he.ne', ENNReal.ofReal_mul nonnegative]
  cases side <;>
    change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull
          deletion.sourceWellFormed.linePathWellFormed presentations epsilon) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d A epsilon) *
      (∫⁻ freeState, ENNReal.ofReal (definition73AssociatedEpsilonFactor d B epsilon) *
        inner freeState ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon)
  all_goals rw [sourcePairing, actual, factors,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]

end

end Boltzmann.Molecule.ActualLiteralSameSideTwoNative
