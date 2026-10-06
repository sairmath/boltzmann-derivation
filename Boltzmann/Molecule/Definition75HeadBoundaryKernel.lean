module

public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.Molecule.Definition73RawAtomStateKernel
public import Boltzmann.Molecule.Definition73ForwardKernelTransport

/-!
# Proposition 7.5: actual head-boundary support of retained kernels

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, especially the fixed head variables before (7.14).

Pointwise preservation of the original head time and its two ordered upper
phases implies almost-everywhere preservation under the actual raw retained
state kernels. This property survives the existing finite forward fold.
Pushing a final-state fiber to its head boundary gives its actual total
mass times a Dirac measure, not an unproved unit Dirac. Arbitrary repeated
atom lists retain their order and multiplicity; empty lists are allowed.

No chronological restriction, initial-seed independence, global associated
Delta measure, physical indicator recursion or full Proposition 7.5 is
claimed. No kernel normalization hypothesis is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

section AbstractInvariance

variable {State Boundary : Type*} [MeasurableSpace State]
  [MeasurableSpace Boundary] [MeasurableSingletonClass Boundary]

/-- Almost-everywhere preservation of one measurable boundary is stable
under successive kernels, without assuming either kernel has mass one. -/
theorem definition73KernelComposition_ae_invariant
    (boundary : State → Boundary) (hboundary : Measurable boundary)
    (previous next : Kernel State State)
    (hprevious : ∀ state, ∀ᵐ final ∂previous state, boundary final = boundary state)
    (hnext : ∀ state, ∀ᵐ final ∂next state, boundary final = boundary state)
    (state : State) :
    ∀ᵐ final ∂(next ∘ₖ previous) state, boundary final = boundary state := by
  apply Kernel.ae_comp_of_ae_ae
    (show MeasurableSet (boundary ⁻¹' {boundary state}) from
      (measurableSet_singleton _).preimage hboundary)
  filter_upwards [hprevious state] with middle hmiddle
  filter_upwards [hnext middle] with final hfinal
  exact hfinal.trans hmiddle

/-- Every entry of the actual forward kernel list preserves the same
measurable boundary, hence so does its finite composition. -/
theorem definition73ForwardKernelComposition_ae_invariant
    (boundary : State → Boundary) (hboundary : Measurable boundary)
    (kernels : List (Kernel State State))
    (hsteps : ∀ kernel ∈ kernels, ∀ state,
      ∀ᵐ final ∂kernel state, boundary final = boundary state)
    (state : State) :
    ∀ᵐ final ∂definition73ForwardKernelComposition kernels state,
      boundary final = boundary state := by
  have hfold : ∀ (steps : List (Kernel State State)) (initial : Kernel State State),
      (∀ start, ∀ᵐ final ∂initial start, boundary final = boundary start) →
      (∀ kernel ∈ steps, ∀ start,
        ∀ᵐ final ∂kernel start, boundary final = boundary start) →
      ∀ start, ∀ᵐ final ∂steps.foldl (fun accumulated next ↦ next ∘ₖ accumulated) initial start,
        boundary final = boundary start := by
    intro steps
    induction steps with
    | nil => intro initial hinitial _; exact hinitial
    | cons next steps ih =>
      intro initial hinitial hsteps start
      exact ih (next ∘ₖ initial)
        (definition73KernelComposition_ae_invariant boundary hboundary initial next
          hinitial (hsteps next (by simp)))
        (fun kernel hmem ↦ hsteps kernel (by simp [hmem])) start
  apply hfold kernels Kernel.id ?_ hsteps state
  intro start
  rw [Kernel.id_apply]
  exact (ae_dirac_iff
    (show MeasurableSet (boundary ⁻¹' {boundary start}) from
      (measurableSet_singleton _).preimage hboundary)).mpr rfl

/-- A preserved boundary has a mass-weighted Dirac pushforward. The actual
total mass is retained, including zero or infinite mass. -/
theorem definition73ForwardKernelComposition_map_invariant_eq_smul_dirac
    (boundary : State → Boundary) (hboundary : Measurable boundary)
    (kernels : List (Kernel State State))
    (hsteps : ∀ kernel ∈ kernels, ∀ state,
      ∀ᵐ final ∂kernel state, boundary final = boundary state)
    (state : State) :
    (definition73ForwardKernelComposition kernels state).map boundary =
      (definition73ForwardKernelComposition kernels state Set.univ) •
        Measure.dirac (boundary state) := by
  rw [Measure.map_congr
    (definition73ForwardKernelComposition_ae_invariant boundary hboundary kernels hsteps state)]
  exact Measure.map_const _ _

end AbstractInvariance

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The original head time and two literal upper-edge readers are jointly
measurable on the all-edge phase/time state. -/
theorem measurable_headBoundary {d : ℕ} :
    Measurable (input.headBoundary (d := d)) := by
  unfold headBoundary
  fun_prop

/-- The actual retained raw atom kernel preserves all three original head
coordinates almost everywhere. Its local-output mass is not normalized. -/
theorem rawAtomStateKernel_ae_headBoundary
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    ∀ᵐ final ∂(input.pullbackDefinition73AtomBranchPresentation presentation).definition73RawAtomStateKernel
        epsilon state, input.headBoundary final = input.headBoundary state := by
  let pulled := input.pullbackDefinition73AtomBranchPresentation presentation
  have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      pulled.updateAllEdgePhaseTimeState state output) :=
    pulled.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  rw [RawIncidence.Definition73AtomBranchPresentation.definition73RawAtomStateKernel_apply]
  apply (ae_map_iff hupdate.aemeasurable
    (show MeasurableSet (input.headBoundary ⁻¹' {input.headBoundary state}) from
      (measurableSet_singleton _).preimage input.measurable_headBoundary)).mpr
  exact Filter.Eventually.of_forall (fun output ↦
    input.headBoundary_pullback_updateAllEdgePhaseTimeState state output presentation)

/-- All actual retained transitions preserve the head boundary after any
literal finite atom list. The step premises are proved, not supplied. -/
theorem retainedRawKernelComposition_ae_headBoundary
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (atoms : List input.deletionTarget.incidence.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    ∀ᵐ final ∂definition73ForwardKernelComposition
        (atoms.map fun atom ↦
          (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
            epsilon) state, input.headBoundary final = input.headBoundary state := by
  apply definition73ForwardKernelComposition_ae_invariant
    input.headBoundary input.measurable_headBoundary
  intro kernel hmem initial
  obtain ⟨atom, _, rfl⟩ := List.mem_map.mp hmem
  exact input.rawAtomStateKernel_ae_headBoundary epsilon initial (presentations atom)

/-- The head-boundary pushforward of the actual retained final-state
measure is its actual total mass times the original boundary Dirac. -/
theorem retainedRawKernelComposition_map_headBoundary
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (atoms : List input.deletionTarget.incidence.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (definition73ForwardKernelComposition
      (atoms.map fun atom ↦
        (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
          epsilon) state).map input.headBoundary =
      (definition73ForwardKernelComposition
        (atoms.map fun atom ↦
          (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
            epsilon) state Set.univ) • Measure.dirac (input.headBoundary state) := by
  rw [Measure.map_congr
    (input.retainedRawKernelComposition_ae_headBoundary epsilon presentations atoms state)]
  exact Measure.map_const _ _

/-- A nonnegative observable of the preserved head boundary integrates to
its original value times the actual composition mass, with no mass-one claim. -/
theorem lintegral_retainedRawKernelComposition_headBoundary
    {d : ℕ} (epsilon : ℝ)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (atoms : List input.deletionTarget.incidence.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (Q : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞) :
    ∫⁻ final, Q (input.headBoundary final)
        ∂definition73ForwardKernelComposition
          (atoms.map fun atom ↦
            (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
              epsilon) state =
      Q (input.headBoundary state) * definition73ForwardKernelComposition
        (atoms.map fun atom ↦
          (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
            epsilon) state Set.univ := by
  calc
    _ = ∫⁻ _, Q (input.headBoundary state)
        ∂definition73ForwardKernelComposition
          (atoms.map fun atom ↦
            (input.pullbackDefinition73AtomBranchPresentation (presentations atom)).definition73RawAtomStateKernel
              epsilon) state := by
      apply lintegral_congr_ae
      filter_upwards [input.retainedRawKernelComposition_ae_headBoundary
        epsilon presentations atoms state] with final hfinal
      exact congrArg Q hfinal
    _ = _ := lintegral_const _

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
