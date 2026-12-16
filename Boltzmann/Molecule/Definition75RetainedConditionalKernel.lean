module

public import Boltzmann.Molecule.Definition75HeadTargetBottomBoundary
public import Boltzmann.Molecule.Definition75JointRetainedKernel
public import Boltzmann.Molecule.Definition75ConditionalKernelCarrier

/-!
# Proposition 7.5: the retained kernel at the exact head-dependent boundary

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the retained integral in (7.14).

The actual retained source schedule, projected to the original head and
the target nonbottom phase/time carrier, is exactly the head Dirac times
the actual target conditional kernel. Its target input is the original
bottom datum with the two replacement ends assigned the original head's
upper phases. Target seed independence removes all other initial target
phases and times; no independence premise is supplied.

The ordered source kernel list uses the exact pulled target presentations
at the inherited target schedule. This covers an empty target schedule,
all natural dimensions and every real radius. Actual s-finiteness supplies
the product-measure hypotheses, without asserting mass one or discarding
zero or infinite mass.

This is the all-real-time retained suffix, not a factorization including
the removed atom's transition. It changes no original C/O kind and makes
no fixed-top, chronological-window, global Delta, ordinary-volume or
physical-indicator assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The literal inherited retained composition splits as its original head
Dirac times the target conditional kernel at the actual replacement boundary.
The target starting state's nonbottom phases and times have been eliminated
by the proved all-seed equality, not by a supplied independence hypothesis. -/
theorem retainedInheritedScheduleRawKernelComposition_map_jointHeadConditional
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (definition73ForwardKernelComposition
      (List.ofFn fun index ↦
        (input.pullbackDefinition73AtomBranchPresentation
          (presentations (input.inheritedTargetSchedule.atomAt index))).definition73RawAtomStateKernel
            epsilon) state).map
        (fun final ↦ (input.headBoundary final,
          definition75RestrictIntegrationPhaseTime
            (input.retainedAssociatedVariablesTransport final))) =
      (Measure.dirac (input.headBoundary state)).prod
        (input.inheritedTargetSchedule.definition75ConditionalIntegrationKernel
          presentations epsilon
          (input.headTargetBottomBoundary (definition73BottomEndPhaseRestriction state.1)
            (input.headBoundary state).2)) := by
  let targetKernel := definition73ForwardKernelComposition
    (List.ofFn fun index ↦
      (presentations (input.inheritedTargetSchedule.atomAt index)).definition73RawAtomStateKernel
        (d := d) epsilon)
  let targetMeasure := targetKernel (input.retainedAssociatedVariablesTransport state)
  letI : IsSFiniteKernel targetKernel := by
    apply isSFiniteKernel_definition73ForwardKernelComposition
    intro kernel hkernel
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hkernel
    exact (presentations (input.inheritedTargetSchedule.atomAt index)).isSFiniteKernel_definition73RawAtomStateKernel
      epsilon
  letI : SFinite targetMeasure := inferInstance
  have hconditional : targetMeasure.map definition75RestrictIntegrationPhaseTime =
      input.inheritedTargetSchedule.definition75ConditionalIntegrationKernel
        presentations epsilon
        (input.headTargetBottomBoundary (definition73BottomEndPhaseRestriction state.1)
          (input.headBoundary state).2) := by
    have hbottom := input.bottomEndPhaseRestriction_retainedAssociatedVariablesTransport state
    have hseed :=
      input.inheritedTargetSchedule.definition75ConditionalIntegrationKernel_apply_eq_of_bottomEndAgreement
        input.deletionTarget_wellFormed.linePathWellFormed presentations epsilon
        (input.headTargetBottomBoundary (definition73BottomEndPhaseRestriction state.1)
          (input.headBoundary state).2)
        (input.retainedAssociatedVariablesTransport state)
        (fun edge ↦ congrFun hbottom edge)
    simpa only [targetMeasure, targetKernel, List.map_ofFn, Function.comp_def] using hseed.symm
  calc
    _ = ((definition73ForwardKernelComposition
        (List.ofFn fun index ↦
          (input.pullbackDefinition73AtomBranchPresentation
            (presentations (input.inheritedTargetSchedule.atomAt index))).definition73RawAtomStateKernel
              epsilon) state).map
          (fun final ↦ (input.headBoundary final,
            input.retainedAssociatedVariablesTransport final))).map
          (Prod.map id definition75RestrictIntegrationPhaseTime) :=
      (Measure.map_map
        (measurable_id.prodMap measurable_definition75RestrictIntegrationPhaseTime)
        (input.measurable_headBoundary.prodMk
          input.measurable_retainedAssociatedVariablesTransport)).symm
    _ = ((Measure.dirac (input.headBoundary state)).prod targetMeasure).map
        (Prod.map id definition75RestrictIntegrationPhaseTime) := by
      rw [input.retainedInheritedScheduleRawKernelComposition_map_jointHeadTail]
    _ = ((Measure.dirac (input.headBoundary state)).map id).prod
        (targetMeasure.map definition75RestrictIntegrationPhaseTime) :=
      (Measure.map_prod_map (Measure.dirac (input.headBoundary state)) targetMeasure
        measurable_id measurable_definition75RestrictIntegrationPhaseTime).symm
    _ = _ := by rw [Measure.map_id, hconditional]

/-- Every measurable nonnegative joint head/tail observable integrates
against the actual target conditional fiber with the original head fixed.
The equality permits unbounded observables and infinite integral values. -/
theorem lintegral_retainedInheritedScheduleRawKernelComposition_jointHeadConditional
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (Q : (ℝ × (PhasePoint d × PhasePoint d)) ×
      Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ∫⁻ final, Q (input.headBoundary final,
        definition75RestrictIntegrationPhaseTime
          (input.retainedAssociatedVariablesTransport final))
      ∂definition73ForwardKernelComposition
        (List.ofFn fun index ↦
          (input.pullbackDefinition73AtomBranchPresentation
            (presentations (input.inheritedTargetSchedule.atomAt index))).definition73RawAtomStateKernel
              epsilon) state =
      ∫⁻ final, Q (input.headBoundary state, final)
        ∂input.inheritedTargetSchedule.definition75ConditionalIntegrationKernel
          presentations epsilon
          (input.headTargetBottomBoundary (definition73BottomEndPhaseRestriction state.1)
            (input.headBoundary state).2) := by
  letI : IsSFiniteKernel
      (input.inheritedTargetSchedule.definition75ConditionalIntegrationKernel
        (d := d) presentations epsilon) :=
    input.inheritedTargetSchedule.isSFiniteKernel_definition75ConditionalIntegrationKernel
      presentations epsilon
  have hmap : Measurable (fun final :
      Definition73AllEdgeRealAssociatedVariables d source.incidence ↦
      (input.headBoundary final, definition75RestrictIntegrationPhaseTime
        (input.retainedAssociatedVariablesTransport final))) :=
    input.measurable_headBoundary.prodMk
      (measurable_definition75RestrictIntegrationPhaseTime.comp
        input.measurable_retainedAssociatedVariablesTransport)
  rw [← lintegral_map hQ hmap,
    input.retainedInheritedScheduleRawKernelComposition_map_jointHeadConditional,
    Measure.dirac_prod,
    lintegral_map hQ measurable_prodMk_left]

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
