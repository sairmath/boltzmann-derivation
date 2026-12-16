module

public import Boltzmann.Molecule.Definition75HeadBoundaryKernel
public import Boltzmann.Molecule.Definition75RetainedRawKernelComposition
public import Boltzmann.Molecule.Definition73ScheduledKernelSFinite
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Proposition 7.5: joint fixed-head and retained-state kernel fibers

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, especially the fixed head variables before (7.14).

The actual finite retained source kernel, pushed to the original head time
and two upper phases together with the reduced shared-edge state, is the
product of the original head Dirac measure and the actual reduced kernel
fiber. The head is fixed, but the retained kernel keeps its original total
mass, including zero or infinite mass. No probability normalization occurs.

Both finite kernel lists use the same ordered list of actual target atoms
and the source uses the exact original-source pulled presentation. The
inherited-schedule specialization retains the literal `List.ofFn` order.
The s-finiteness needed for the Dirac product is proved from the actual
target atom kernels, not supplied as a hypothesis.

These are final-state fiber identities. They do not impose chronological
time windows, construct a global associated Delta measure, establish the
physical-indicator recursion, or prove the complete Proposition 7.5.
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

/-- The joint original head and reduced-state fiber is a head Dirac times
the actual reduced finite raw kernel fiber. Every per-step transport and
head-preservation premise is discharged by the actual retained kernels. -/
theorem retainedRawKernelComposition_map_jointHeadTail
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (atoms : List input.deletionTarget.incidence.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (definition73ForwardKernelComposition
      (atoms.map fun atom ↦
        (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
          epsilon) state).map
        (fun final ↦ (input.headBoundary final, input.retainedAssociatedVariablesTransport final)) =
      (Measure.dirac (input.headBoundary state)).prod
        (definition73ForwardKernelComposition
          (atoms.map fun atom ↦ (presentations atom).definition73RawAtomStateKernel epsilon)
          (input.retainedAssociatedVariablesTransport state)) := by
  let sourceMeasure := definition73ForwardKernelComposition
    (atoms.map fun atom ↦
      (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
        epsilon) state
  let targetKernel := definition73ForwardKernelComposition
    (atoms.map fun atom ↦ (presentations atom).definition73RawAtomStateKernel (d := d) epsilon)
  let targetMeasure := targetKernel (input.retainedAssociatedVariablesTransport state)
  letI : IsSFiniteKernel targetKernel := by
    apply isSFiniteKernel_definition73ForwardKernelComposition
    intro kernel hmem
    obtain ⟨atom, _, rfl⟩ := List.mem_map.mp hmem
    exact (presentations atom).isSFiniteKernel_definition73RawAtomStateKernel epsilon
  letI : SFinite targetMeasure := inferInstance
  have hhead : ∀ᵐ final ∂sourceMeasure,
      input.headBoundary final = input.headBoundary state :=
    input.retainedRawKernelComposition_ae_headBoundary epsilon presentations atoms state
  have htransport : sourceMeasure.map input.retainedAssociatedVariablesTransport = targetMeasure :=
    input.retainedRawAtomKernelComposition_map_apply epsilon presentations atoms state
  change sourceMeasure.map
      (fun final ↦ (input.headBoundary final, input.retainedAssociatedVariablesTransport final)) =
    (Measure.dirac (input.headBoundary state)).prod targetMeasure
  calc
    _ = sourceMeasure.map
        (fun final ↦ (input.headBoundary state, input.retainedAssociatedVariablesTransport final)) := by
      apply Measure.map_congr
      filter_upwards [hhead] with final hfinal
      exact Prod.ext hfinal rfl
    _ = (sourceMeasure.map input.retainedAssociatedVariablesTransport).map
        (Prod.mk (input.headBoundary state)) :=
      (Measure.map_map measurable_prodMk_left
        input.measurable_retainedAssociatedVariablesTransport).symm
    _ = targetMeasure.map (Prod.mk (input.headBoundary state)) := by rw [htransport]
    _ = _ := (Measure.dirac_prod (ν := targetMeasure) (input.headBoundary state)).symm

/-- A measurable nonnegative observable of both the original head and the
retained state integrates against the actual reduced kernel with the head
fixed at its original value. No total-mass factor is discarded. -/
theorem lintegral_retainedRawKernelComposition_jointHeadTail
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (atoms : List input.deletionTarget.incidence.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (Q : (ℝ × (PhasePoint d × PhasePoint d)) ×
      Definition73AllEdgeRealAssociatedVariables d input.deletionTarget.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ∫⁻ final, Q (input.headBoundary final, input.retainedAssociatedVariablesTransport final)
        ∂definition73ForwardKernelComposition
          (atoms.map fun atom ↦
            (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
              epsilon) state =
      ∫⁻ final, Q (input.headBoundary state, final)
        ∂definition73ForwardKernelComposition
          (atoms.map fun atom ↦ (presentations atom).definition73RawAtomStateKernel epsilon)
          (input.retainedAssociatedVariablesTransport state) := by
  calc
    _ = ∫⁻ final, Q (input.headBoundary state, input.retainedAssociatedVariablesTransport final)
        ∂definition73ForwardKernelComposition
          (atoms.map fun atom ↦
            (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
              epsilon) state := by
      apply lintegral_congr_ae
      filter_upwards [input.retainedRawKernelComposition_ae_headBoundary
        epsilon presentations atoms state] with final hfinal
      exact congrArg Q (Prod.ext hfinal rfl)
    _ = _ := input.lintegral_retainedRawAtomKernelComposition epsilon presentations atoms state
      (fun final ↦ Q (input.headBoundary state, final)) (hQ.comp measurable_prodMk_left)

/-- Concrete inherited-schedule specialization, retaining the exact atom
order and every kernel in the literal `List.ofFn` lists. The target may have
no atoms; then the two retained compositions are identity kernels. -/
theorem retainedInheritedScheduleRawKernelComposition_map_jointHeadTail
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (definition73ForwardKernelComposition
      (List.ofFn fun index ↦
        (input.pullbackDefinition73AtomBranchPresentation
          (presentations (input.inheritedTargetSchedule.atomAt index))).definition73RawAtomStateKernel
            epsilon) state).map
        (fun final ↦ (input.headBoundary final, input.retainedAssociatedVariablesTransport final)) =
      (Measure.dirac (input.headBoundary state)).prod
        (definition73ForwardKernelComposition
          (List.ofFn fun index ↦
            (presentations (input.inheritedTargetSchedule.atomAt index)).definition73RawAtomStateKernel
              epsilon) (input.retainedAssociatedVariablesTransport state)) := by
  simpa only [List.map_ofFn, Function.comp_def] using
    input.retainedRawKernelComposition_map_jointHeadTail epsilon presentations
      (List.ofFn input.inheritedTargetSchedule.atomAt) state

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
