module

public import Boltzmann.Molecule.Definition75RetainedConditionalKernel
public import Boltzmann.Molecule.Definition75SourceHeadScheduleSplit
public import Boltzmann.Molecule.Definition75HeadPresentation
public import Boltzmann.Molecule.Definition75AssembledPresentationFamily

/-!
# Proposition 7.5: exact original-head and conditional-tail recursion

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the head/retained integration in (7.14).

The complete original source schedule, using the constructed site-aligned
head presentation and exact pulled retained presentations, executes the
original head transition first and the inherited retained schedule next.
The nonnegative joint integral then factors through the actual head local
output and the actual target conditional kernel. Its target bottom datum
is the original bottom boundary with the two replacement phases supplied
by that ordered head output. Every other seed coordinate is eliminated by
the proved target seed independence.

All source C/O kinds remain original, including the removed atom's actual
raw regular-contact kernel. The literal atom lists and presentations, head
coordinates, bottom-update invariance and s-finiteness are proved, not
supplied as alignment, independence or normalization assumptions. Empty
retained schedules and arbitrary nonnegative extended-real observables are
included.

This is an all-real-time raw-kernel identity. It does not impose a closed
or strict chronological domain, remove endpoint mass, identify a singular
kernel with ordinary volume, construct the global associated Delta, or
establish the physical-indicator recursion or full Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem forwardKernelComposition_cons
    {State : Type*} [MeasurableSpace State]
    (first : Kernel State State) (rest : List (Kernel State State)) :
    definition73ForwardKernelComposition (first :: rest) =
      definition73ForwardKernelComposition rest ∘ₖ first := by
  induction rest using List.reverseRecOn with
  | nil => simp [definition73ForwardKernelComposition]
  | append_singleton rest last ih =>
      change definition73ForwardKernelComposition ((first :: rest) ++ [last]) =
        definition73ForwardKernelComposition (rest ++ [last]) ∘ₖ first
      simp only [definition73ForwardKernelComposition_append_singleton,
        ih, Kernel.comp_assoc]

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The complete original source composition executes the actual original
head first, followed by the literal inherited retained kernel list. -/
theorem assembledSourceRawKernelComposition_eq_head_retained
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily) :
    definition73ForwardKernelComposition
      ((List.ofFn input.schedule.atomAt).map fun atom ↦
        (input.assembledPresentationFamily input.headPresentation presentations atom).definition73RawAtomStateKernel
          (d := d) epsilon) =
      definition73ForwardKernelComposition
        (List.ofFn fun index ↦
          (input.pullbackDefinition73AtomBranchPresentation
            (presentations (input.inheritedTargetSchedule.atomAt index))).definition73RawAtomStateKernel
              epsilon) ∘ₖ
        input.headPresentation.definition73RawAtomStateKernel epsilon := by
  rw [input.sourceScheduledReaderList_eq_head_cons_retained]
  simp only [input.assembledPresentationFamily_head,
    input.assembledPresentationFamily_retained, List.map_ofFn, Function.comp_def,
    forwardKernelComposition_cons]

/-- An actual head update preserves every original bottom phase, including
empty ends. This is pointwise for every output, not a mass-one assertion. -/
private theorem headPresentation_update_bottom {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (output : Definition73LocalPhaseTimeOutput d) :
    definition73BottomEndPhaseRestriction
        (input.headPresentation.updateAllEdgePhaseTimeState state output).1 =
      definition73BottomEndPhaseRestriction state.1 := by
  funext edge
  exact input.headPresentation.updateOutgoingAllEdgePhase_apply_bottomEnd
    input.wellFormed.linePathWellFormed state.1 output.1 edge.1 edge.2

/-- The full original source joint integral is the actual original head
output integral followed by the exact target conditional fiber. The head
time and ordered phases are the literal output coordinates, and the only
target boundary parameters are original bottom phases and those outputs. -/
theorem lintegral_assembledSourceRawKernelComposition_headConditional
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
        ((List.ofFn input.schedule.atomAt).map fun atom ↦
          (input.assembledPresentationFamily input.headPresentation presentations atom).definition73RawAtomStateKernel
            epsilon) state =
      ∫⁻ output : Definition73LocalPhaseTimeOutput d,
        ∫⁻ final, Q ((output.2, output.1), final)
        ∂input.inheritedTargetSchedule.definition75ConditionalIntegrationKernel
          presentations epsilon
          (input.headTargetBottomBoundary (definition73BottomEndPhaseRestriction state.1) output.1)
        ∂input.headPresentation.definition73RawAtomPhaseTimeKernel epsilon state := by
  let tailKernel := definition73ForwardKernelComposition
    (List.ofFn fun index ↦
      (input.pullbackDefinition73AtomBranchPresentation
        (presentations (input.inheritedTargetSchedule.atomAt index))).definition73RawAtomStateKernel
          (d := d) epsilon)
  letI : IsSFiniteKernel tailKernel := by
    apply isSFiniteKernel_definition73ForwardKernelComposition
    intro kernel hkernel
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hkernel
    exact (input.pullbackDefinition73AtomBranchPresentation
      (presentations (input.inheritedTargetSchedule.atomAt index))).isSFiniteKernel_definition73RawAtomStateKernel
        epsilon
  have hmap : Measurable (fun final :
      Definition73AllEdgeRealAssociatedVariables d source.incidence ↦
      (input.headBoundary final, definition75RestrictIntegrationPhaseTime
        (input.retainedAssociatedVariablesTransport final))) :=
    input.measurable_headBoundary.prodMk
      (measurable_definition75RestrictIntegrationPhaseTime.comp
        input.measurable_retainedAssociatedVariablesTransport)
  have hread : Measurable (fun final :
      Definition73AllEdgeRealAssociatedVariables d source.incidence ↦
      Q (input.headBoundary final, definition75RestrictIntegrationPhaseTime
        (input.retainedAssociatedVariablesTransport final))) :=
    hQ.comp hmap
  have htailIntegral : Measurable (fun middle :
      Definition73AllEdgeRealAssociatedVariables d source.incidence ↦
      ∫⁻ final, Q (input.headBoundary final,
        definition75RestrictIntegrationPhaseTime
          (input.retainedAssociatedVariablesTransport final)) ∂tailKernel middle) :=
    hread.lintegral_kernel
  have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      input.headPresentation.updateAllEdgePhaseTimeState state output) :=
    input.headPresentation.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ middle, ∫⁻ final, Q (input.headBoundary final,
          definition75RestrictIntegrationPhaseTime
            (input.retainedAssociatedVariablesTransport final)) ∂tailKernel middle
        ∂input.headPresentation.definition73RawAtomStateKernel epsilon state := by
      rw [input.assembledSourceRawKernelComposition_eq_head_retained]
      exact Kernel.lintegral_comp tailKernel
        (input.headPresentation.definition73RawAtomStateKernel epsilon) state hread
    _ = ∫⁻ output : Definition73LocalPhaseTimeOutput d,
        ∫⁻ final, Q (input.headBoundary final,
          definition75RestrictIntegrationPhaseTime
            (input.retainedAssociatedVariablesTransport final))
        ∂tailKernel (input.headPresentation.updateAllEdgePhaseTimeState state output)
        ∂input.headPresentation.definition73RawAtomPhaseTimeKernel epsilon state := by
      rw [input.headPresentation.definition73RawAtomStateKernel_apply,
        lintegral_map htailIntegral hupdate]
    _ = _ := by
      apply lintegral_congr
      intro output
      have htail :=
        input.lintegral_retainedInheritedScheduleRawKernelComposition_jointHeadConditional
          epsilon presentations
          (input.headPresentation.updateAllEdgePhaseTimeState state output) Q hQ
      simpa only [tailKernel,
        input.headBoundary_headPresentation_updateAllEdgePhaseTimeState,
        input.headPresentation_update_bottom] using htail

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
