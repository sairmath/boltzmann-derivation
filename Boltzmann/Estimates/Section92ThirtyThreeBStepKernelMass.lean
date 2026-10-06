module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBLaws

/-!
# The mass of the `{33B}` step kernel through its leaf kernel

Locked arXiv:2408.07818v3, Definition 8.12 and Proposition 8.14 (printed
pp. 71–73) and Proposition 9.3(2) (pp. 78–82).

The `{33B}` step kernel `TwoSidedLeaf.stepKernel` integrates a parent test as
the leaf kernel at the copied boundary of the current free state, after
recovering the parent from the free state and the leaf state. The leaf kernel
of every geometry charges only leaf states carrying the prescribed fixed top
and fixed bottom (`TwoSidedLeaf.lintegral_kernel_congr`), and such a leaf state
is read back from the recovered parent (`twoSidedLeaf_readback`). Hence a
parent set described through the leaf reader has, under the step kernel, the
leaf kernel's mass of the leaf set (`stepKernel_leafReader_preimage`). This
is how the pointwise Proposition 9.3(2) bound of the leaf kernel pays the
`{33B}` node of the extended fold.

Nonclaims: no estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ThirtyThreeBStepKernelMass

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MixedFixedRootComposition MixedFixedRootComposition.ThirtyThreeB
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- **The leaf kernel of every geometry charges only leaf states carrying the
prescribed fixed top and fixed bottom.** -/
theorem TwoSidedLeaf.lintegral_kernel_congr {L : MoleculeData} {lwf : L.WellFormed}
    (leaf : TwoSidedLeaf L lwf) {epsilon : ℝ} (he : 0 < epsilon)
    (pair : PhasePoint d × PhasePoint d)
    (P P' : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (hP : Measurable P) (hP' : Measurable P')
    (same : ∀ state : Definition73AllEdgeRealAssociatedVariables d L.incidence,
      state.1 leaf.topEdge = pair.1 → state.1 leaf.bottomEdge.1 = pair.2 → P state = P' state) :
    ∫⁻ state, P state ∂leaf.kernel d epsilon pair =
      ∫⁻ state, P' state ∂leaf.kernel d epsilon pair := by
  cases leaf with
  | serial g => exact g.leafKernel_congr he pair P P' hP hP' same
  | nonserial g =>
      change ∫⁻ state, P state ∂((g.kernel d epsilon).restrict
          (g.measurableSet_separated d epsilon)) pair =
        ∫⁻ state, P' state ∂((g.kernel d epsilon).restrict
          (g.measurableSet_separated d epsilon)) pair
      rw [Kernel.restrict_apply,
        ← lintegral_indicator (g.measurableSet_separated d epsilon),
        ← lintegral_indicator (g.measurableSet_separated d epsilon)]
      apply g.kernel_congr epsilon pair
      intro state reads
      have charted := congrArg (g.chart d) reads
      rw [MeasurableEquiv.apply_symm_apply, g.chart_restrict] at charted
      have equal := same state (congrArg Prod.fst charted) (congrArg Prod.snd charted)
      by_cases inside : state ∈ g.Separated d epsilon
      · rw [Set.indicator_of_mem inside, Set.indicator_of_mem inside]
        exact equal
      · rw [Set.indicator_of_notMem inside, Set.indicator_of_notMem inside]

variable {data : MoleculeData} {wf : data.WellFormed} {selection : Finset data.incidence.Atom}

/-- A leaf state carrying the copied boundary of the free state is read back
from the recovered parent. -/
theorem twoSidedLeaf_readback (full : data.IsFull)
    (leaf : TwoSidedLeaf (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection false).incidence)
    (topRead : state.1 leaf.topEdge = copiedBoundary data wf selection full d free
      ⟨leaf.topEdge, leaf.topEdge_fixed⟩)
    (bottomRead : state.1 leaf.bottomEdge.1 = copiedBoundary data wf selection full d free
      ⟨leaf.bottomEdge.1, leaf.bottomEdge_fixed⟩) :
    leafReader data wf selection d (recoverOriginalCutPair data wf selection d (free, state)) =
      state := by
  apply leafReader_recover data wf selection full (free, state)
  rintro ⟨edge, fixedEdge⟩
  rcases leaf.fixed_cases edge fixedEdge with top | bottom
  · have same : (⟨edge, fixedEdge⟩ : Definition73FixedEdge
        (generalCutOutputData data wf selection false).incidence) =
        ⟨leaf.topEdge, leaf.topEdge_fixed⟩ := Subtype.ext top
    rw [same]
    exact topRead
  · have same : (⟨edge, fixedEdge⟩ : Definition73FixedEdge
        (generalCutOutputData data wf selection false).incidence) =
        ⟨leaf.bottomEdge.1, leaf.bottomEdge_fixed⟩ := Subtype.ext bottom
    rw [same]
    exact bottomRead

/-- **The step kernel's mass of a leaf-read parent set is the leaf kernel's
mass of the leaf set, at the copied boundary of the free state.** -/
theorem stepKernel_leafReader_preimage (full : data.IsFull)
    (leaf : TwoSidedLeaf (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    {epsilon : ℝ} (he : 0 < epsilon)
    (T : Set (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection false).incidence))
    (measurableT : MeasurableSet T)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    leaf.stepKernel full d epsilon free (leafReader data wf selection d ⁻¹' T) =
      leaf.kernel d epsilon
        (copiedBoundary data wf selection full d free ⟨leaf.topEdge, leaf.topEdge_fixed⟩,
          copiedBoundary data wf selection full d free
            ⟨leaf.bottomEdge.1, leaf.bottomEdge_fixed⟩) T := by
  have parentMeasurable : MeasurableSet (leafReader data wf selection d ⁻¹' T) :=
    measurable_leafReader data wf selection d measurableT
  have recovered : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection false).incidence =>
      recoverOriginalCutPair data wf selection d (free, state)) :=
    (measurable_recoverOriginalCutPair data wf selection (d := d)).comp
      (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator_one parentMeasurable, ← lintegral_indicator_one measurableT]
  unfold TwoSidedLeaf.stepKernel
  rw [lintegral_twoSidedStepKernel full leaf.topEdge_fixed leaf.bottomEdge_fixed _
    ((measurable_one.indicator parentMeasurable)) free]
  apply TwoSidedLeaf.lintegral_kernel_congr leaf he _ _ _
    ((measurable_one.indicator parentMeasurable).comp recovered)
    (measurable_one.indicator measurableT)
  intro state topRead bottomRead
  have read := twoSidedLeaf_readback full leaf free state topRead bottomRead
  change (leafReader data wf selection d ⁻¹' T).indicator 1
      (recoverOriginalCutPair data wf selection d (free, state)) = T.indicator 1 state
  rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, read]
  rfl

end

end Boltzmann.Estimates.Section92ThirtyThreeBStepKernelMass
