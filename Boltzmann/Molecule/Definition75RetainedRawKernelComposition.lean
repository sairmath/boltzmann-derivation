module

public import Boltzmann.Molecule.Definition75SmallestAtomStateUpdateBridge
public import Boltzmann.Molecule.Definition73ForwardKernelTransport
public import Boltzmann.Molecule.Definition73RawAtomStateKernel

/-!
# Proposition 7.5: finite retained raw state-kernel transport

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, especially the retained variables in (7.14).

The actual retained atom kernels, not arbitrary supplied transition laws,
commute with the explicit original C/O source-to-target state projection.
One target presentation family fixes all branch choices; the source uses
its exact original-source pullback. The finite composition theorem proves
each required one-step identity from the actual regular-contact kernels
and shared-edge updates. An explicit list equality identifies the inherited
target schedule with the positive original source indices in order.

Arbitrary lists may repeat atoms; the inherited-schedule specialization
uses the actual `List.ofFn` enumeration. Neither result includes the removed
head transition, imposes chronological time windows, or identifies the
global associated Delta distribution and physical-indicator recursion.
These conclusions are not the complete Proposition 7.5 identity.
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

/-- Exact finite transport for the actual retained raw atom kernels. Each
one-step premise is discharged here, using the original retained kind and
literal pulled presentation; it is not an extra hypothesis. -/
theorem retainedRawAtomKernelComposition_map
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (atoms : List input.deletionTarget.incidence.Atom) :
    (definition73ForwardKernelComposition
      (atoms.map fun atom ↦
        (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
          (d := d) epsilon)).map input.retainedAssociatedVariablesTransport =
      (definition73ForwardKernelComposition
        (atoms.map fun atom ↦ (presentations atom).definition73RawAtomStateKernel epsilon)).comap
          input.retainedAssociatedVariablesTransport
          input.measurable_retainedAssociatedVariablesTransport := by
  apply definition73ForwardKernelComposition_map_eq_comap
  intro atom _
  exact input.rawStateUpdateKernel_map_retainedAssociatedVariablesTransport
    epsilon (presentations atom)

/-- Fiberwise equality at the actual source initial state, without a
normalization, finiteness, or bijectivity assumption on the state projection. -/
theorem retainedRawAtomKernelComposition_map_apply
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (atoms : List input.deletionTarget.incidence.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (definition73ForwardKernelComposition
      (atoms.map fun atom ↦
        (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
          epsilon) state).map input.retainedAssociatedVariablesTransport =
      definition73ForwardKernelComposition
        (atoms.map fun atom ↦ (presentations atom).definition73RawAtomStateKernel epsilon)
        (input.retainedAssociatedVariablesTransport state) := by
  have h := congrArg (fun kernel ↦ kernel state)
    (input.retainedRawAtomKernelComposition_map epsilon presentations atoms)
  simpa only [Kernel.map_apply _ input.measurable_retainedAssociatedVariablesTransport,
    Kernel.comap_apply] using h

/-- Measurable nonnegative final-state observables have exactly the reduced
composition integral. The source observable reads the actual projected
final shared-edge state, not independent atom coordinates. -/
theorem lintegral_retainedRawAtomKernelComposition
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (atoms : List input.deletionTarget.incidence.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d input.deletionTarget.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ∫⁻ final, Q (input.retainedAssociatedVariablesTransport final)
        ∂definition73ForwardKernelComposition
          (atoms.map fun atom ↦
            (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
              epsilon) state =
      ∫⁻ final, Q final
        ∂definition73ForwardKernelComposition
          (atoms.map fun atom ↦ (presentations atom).definition73RawAtomStateKernel epsilon)
          (input.retainedAssociatedVariablesTransport state) := by
  rw [← MeasureTheory.lintegral_map hQ input.measurable_retainedAssociatedVariablesTransport,
    input.retainedRawAtomKernelComposition_map_apply epsilon presentations atoms state]

/-- Literal list bridge: pulled inherited schedule atoms are precisely the
positive original schedule indices, in their original order. This is not
an equality merely of lengths or underlying sets. -/
theorem retainedInheritedScheduleAtomList_eq_positiveSourceIndices :
    (List.ofFn input.inheritedTargetSchedule.atomAt).map
        (fun atom ↦ (input.retainedAtomEquiv.symm atom).1) =
      List.ofFn (fun index ↦
        input.schedule.atomAt (input.positiveSourceIndexOrderIso index).1) := by
  rw [List.map_ofFn]
  congr 1
  funext index
  exact input.retainedAtomEquiv_symm_inheritedTargetSchedule_atomAt index

/-- Concrete inherited-schedule specialization. Both kernel lists use
the exact same retained atom indices; the preceding list bridge identifies
their original source atoms with the positive source schedule positions. -/
theorem retainedInheritedScheduleRawKernelComposition_map
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily) :
    (definition73ForwardKernelComposition
      (List.ofFn fun index ↦
        (input.pullbackDefinition73AtomBranchPresentation
          (presentations (input.inheritedTargetSchedule.atomAt index))).definition73RawAtomStateKernel
            (d := d) epsilon)).map input.retainedAssociatedVariablesTransport =
      (definition73ForwardKernelComposition
        (List.ofFn fun index ↦
          (presentations (input.inheritedTargetSchedule.atomAt index)).definition73RawAtomStateKernel
            epsilon)).comap input.retainedAssociatedVariablesTransport
              input.measurable_retainedAssociatedVariablesTransport := by
  simpa only [List.map_ofFn, Function.comp_def] using
    input.retainedRawAtomKernelComposition_map (d := d) epsilon presentations
      (List.ofFn input.inheritedTargetSchedule.atomAt)

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
