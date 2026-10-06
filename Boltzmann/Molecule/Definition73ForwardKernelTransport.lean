module

public import Boltzmann.Molecule.Definition73DescendantKernelRecursion
public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Data.List.Forall2

/-!
# Definition 7.3: exact transport of finite forward kernel compositions

This module lifts literal per-step map/comap identities through the existing
forward kernel composition. A measurable state projection may forget
coordinates; neither bijectivity nor preservation of probability mass is
required. The lists are aligned by `List.Forall₂`, or by two maps of the
same actual index list, rather than by a cardinality equation.

The proof uses unconditional Mathlib `Kernel.map_comp`, `Kernel.comp_map`
and input-comap identities, followed by `List.rel_foldl`. Consequently no
s-finiteness premise is needed for these transport identities. The existing
`isSFiniteKernel_definition73ForwardKernelComposition` in
`Definition73ScheduledKernelSFinite` separately supplies s-finiteness from
the exact list-member hypotheses when an application needs it.

The existing order is retained: in `[K0, ..., Kn]`, K0 acts first and Kn
acts last. Empty lists give identity kernels on the two different state
spaces. No atom-kernel transport premise is constructed here, and no
singular integral or paper conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {SourceState TargetState : Type*}
  [MeasurableSpace SourceState] [MeasurableSpace TargetState]

private theorem kernelComposition_comap
    (projection : SourceState → TargetState) (hprojection : Measurable projection)
    (previous next : Kernel TargetState TargetState) :
    (next ∘ₖ previous).comap projection hprojection =
      next ∘ₖ (previous.comap projection hprojection) := by
  ext state set hset
  rfl

/-- Two exact map/comap identities compose in the same execution order:
the previous kernel acts first and the next one acts last. No s-finiteness,
Markov, or injectivity premise is needed. -/
theorem definition73KernelComposition_map_eq_comap
    (projection : SourceState → TargetState) (hprojection : Measurable projection)
    (sourcePrevious : Kernel SourceState SourceState)
    (targetPrevious : Kernel TargetState TargetState)
    (sourceNext : Kernel SourceState SourceState)
    (targetNext : Kernel TargetState TargetState)
    (hprevious : sourcePrevious.map projection =
      targetPrevious.comap projection hprojection)
    (hnext : sourceNext.map projection = targetNext.comap projection hprojection) :
    (sourceNext ∘ₖ sourcePrevious).map projection =
      (targetNext ∘ₖ targetPrevious).comap projection hprojection := by
  calc
    _ = (sourceNext.map projection) ∘ₖ sourcePrevious :=
      Kernel.map_comp sourcePrevious sourceNext projection
    _ = (targetNext.comap projection hprojection) ∘ₖ sourcePrevious := by rw [hnext]
    _ = targetNext ∘ₖ (sourcePrevious.map projection) :=
      (Kernel.comp_map sourcePrevious targetNext hprojection).symm
    _ = targetNext ∘ₖ (targetPrevious.comap projection hprojection) := by rw [hprevious]
    _ = _ := (kernelComposition_comap projection hprojection targetPrevious targetNext).symm

/-- Exact transport of aligned literal lists under the existing forward
fold. Alignment retains every pair and its position; equal lengths alone
do not satisfy the premise. The empty-list case transports both identities. -/
theorem definition73ForwardKernelComposition_map_eq_comap_of_forall₂
    (projection : SourceState → TargetState) (hprojection : Measurable projection)
    {sourceKernels : List (Kernel SourceState SourceState)}
    {targetKernels : List (Kernel TargetState TargetState)}
    (haligned : List.Forall₂
      (fun sourceKernel targetKernel ↦
        sourceKernel.map projection = targetKernel.comap projection hprojection)
      sourceKernels targetKernels) :
    (definition73ForwardKernelComposition sourceKernels).map projection =
      (definition73ForwardKernelComposition targetKernels).comap projection hprojection := by
  unfold definition73ForwardKernelComposition
  apply List.rel_foldl
    (P := fun sourceKernel : Kernel SourceState SourceState ↦
      fun targetKernel : Kernel TargetState TargetState ↦
        sourceKernel.map projection = targetKernel.comap projection hprojection)
    (R := fun sourceKernel : Kernel SourceState SourceState ↦
      fun targetKernel : Kernel TargetState TargetState ↦
        sourceKernel.map projection = targetKernel.comap projection hprojection)
  · intro sourcePrevious targetPrevious hprevious sourceNext targetNext hnext
    exact definition73KernelComposition_map_eq_comap projection hprojection
      sourcePrevious targetPrevious sourceNext targetNext hprevious hnext
  · rw [Kernel.id_map hprojection, Kernel.id_comap hprojection]
  · exact haligned

/-- Common-index specialization for two literal kernel lists generated from
the same ordered list of actual indices. Every visited index carries its
own exact kernel transport identity. Repeated indices retain multiplicity. -/
theorem definition73ForwardKernelComposition_map_eq_comap
    {Index : Type*} (indices : List Index)
    (sourceKernel : Index → Kernel SourceState SourceState)
    (targetKernel : Index → Kernel TargetState TargetState)
    (projection : SourceState → TargetState) (hprojection : Measurable projection)
    (hsteps : ∀ index ∈ indices, (sourceKernel index).map projection =
      (targetKernel index).comap projection hprojection) :
    (definition73ForwardKernelComposition (indices.map sourceKernel)).map projection =
      (definition73ForwardKernelComposition (indices.map targetKernel)).comap
        projection hprojection := by
  apply definition73ForwardKernelComposition_map_eq_comap_of_forall₂
    projection hprojection
  simpa only [List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same] using hsteps

/-- Fiberwise transport at each actual source initial state. The source
final-state measure is pushed forward by the same measurable projection. -/
theorem definition73ForwardKernelComposition_map_apply_eq_of_forall₂
    (projection : SourceState → TargetState) (hprojection : Measurable projection)
    {sourceKernels : List (Kernel SourceState SourceState)}
    {targetKernels : List (Kernel TargetState TargetState)}
    (haligned : List.Forall₂
      (fun sourceKernel targetKernel ↦
        sourceKernel.map projection = targetKernel.comap projection hprojection)
      sourceKernels targetKernels)
    (state : SourceState) :
    (definition73ForwardKernelComposition sourceKernels state).map projection =
      definition73ForwardKernelComposition targetKernels (projection state) := by
  have h := congrArg (fun kernel : Kernel SourceState TargetState ↦ kernel state)
    (definition73ForwardKernelComposition_map_eq_comap_of_forall₂
      projection hprojection haligned)
  simpa only [Kernel.map_apply _ hprojection, Kernel.comap_apply] using h

/-- Measurable nonnegative observables of the projected final state have
exactly the target forward-composition integral, at the projected initial
state. No normalization or finiteness of the integral is assumed. -/
theorem lintegral_definition73ForwardKernelComposition_transport_of_forall₂
    (projection : SourceState → TargetState) (hprojection : Measurable projection)
    {sourceKernels : List (Kernel SourceState SourceState)}
    {targetKernels : List (Kernel TargetState TargetState)}
    (haligned : List.Forall₂
      (fun sourceKernel targetKernel ↦
        sourceKernel.map projection = targetKernel.comap projection hprojection)
      sourceKernels targetKernels)
    (state : SourceState) (Q : TargetState → ℝ≥0∞) (hQ : Measurable Q) :
    ∫⁻ final, Q (projection final)
        ∂definition73ForwardKernelComposition sourceKernels state =
      ∫⁻ final, Q final
        ∂definition73ForwardKernelComposition targetKernels (projection state) := by
  rw [← MeasureTheory.lintegral_map hQ hprojection,
    definition73ForwardKernelComposition_map_apply_eq_of_forall₂
      projection hprojection haligned state]

end

end Boltzmann.Molecule
