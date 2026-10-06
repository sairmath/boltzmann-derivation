module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNode
public import Boltzmann.Molecule.MixedFixedRootCompositionPlus
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback

/-!
# Reading a recovered parent state back through its cut

Locked arXiv:2408.07818v3, Definition 8.12 (printed pp. 71–72) and
Proposition 8.14 (p. 72).

For a cut of a FULL parent, the existing `ActualNativeKeptFreeReadback.freeReader`
reads the free output state of a parent state through the actual whole cut,
and returns the free state of EVERY recovered pair
(`ActualNativeKeptFreeReadback.freeReader_recover_of_full`). Here:

* `leafReader` reads the fixed output state the same way;
  `leafReader_recover`: it returns the fixed state of a recovered pair
  whenever the fixed state carries the copied boundary of the free state
  (the new fixed copies then agree with their anchors,
  `newFixedCopiesAgree_iff`);
* `lintegral_mul_freeReader_of_shape`: for every kernel of the recovered shape
  `(Kernel.id ×ₖ N).map recover`, a factor read from the free output of the
  output state is the same factor of the current free state. Every kept step
  kernel has this shape, by definition (`keptStep_kernel_shape`), and so does
  every `{33B}` step kernel (`twoSidedStepKernel`).

## Nonclaims

No measure-theoretic identity beyond these readbacks; no regularity is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open GeneralCutRawStateRecovery MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutPhaseEmbedding
open ActualNativeKeptFreeReadback
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

variable {d : ℕ}

/-- The fixed output state read from a parent state through the actual cut. -/
def leafReader (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence :=
  generalCutOutputState data wf selection false
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)

theorem measurable_leafReader (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) :
    Measurable (leafReader data wf selection d) :=
  (GeneralCutOutputAtomKernel.measurable_generalCutOutputState data wf selection false).comp
    (RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction.measurable_generalCutOriginalState
      wf.linePathWellFormed wf.parentAcyclic selection d)

/-- **The fixed output of a recovered parent state** is the fixed state of the
pair, whenever the fixed state carries the copied boundary of the free
state. -/
theorem leafReader_recover (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull)
    (pair : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence ×
      Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence)
    (copied : ∀ edge : Definition73FixedEdge (Out data wf selection false).incidence,
      pair.2.1 edge.val = copiedBoundary data wf selection full d pair.1 edge) :
    leafReader data wf selection d (recoverOriginalCutPair data wf selection d pair) = pair.2 := by
  have agreeOutputs : ∀ edge : Definition73FixedEdge (Out data wf selection false).incidence,
      (generalCutOutputState data wf selection false (wholeOf data wf selection pair)).1
          edge.val =
        copiedBoundary data wf selection full d
          (generalCutOutputState data wf selection true (wholeOf data wf selection pair)) edge := by
    intro edge
    rw [outputState_wholeOf_true data wf selection pair,
      outputState_wholeOf_false data wf selection pair]
    exact copied edge
  have agree : NewFixedCopiesAgree wf.linePathWellFormed wf.parentAcyclic selection d
      (wholeOf data wf selection pair).1 :=
    (newFixedCopiesAgree_iff data wf selection full (wholeOf data wf selection pair)).mpr
      agreeOutputs
  have phases : generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d
      (recoverOriginalPhases wf.linePathWellFormed wf.parentAcyclic selection d
        (wholeOf data wf selection pair).1) = (wholeOf data wf selection pair).1 :=
    generalCutPhaseReader_recover_of_agree wf.linePathWellFormed wf.parentAcyclic selection d
      _ agree
  have whole : generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection
      (recoverOriginalCutPair data wf selection d pair) = wholeOf data wf selection pair := by
    rw [recoverOriginalCutPair_eq_wholeOf]
    change (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d
      (recoverOriginalPhases wf.linePathWellFormed wf.parentAcyclic selection d
        (wholeOf data wf selection pair).1), (wholeOf data wf selection pair).2) = _
    rw [phases]
    rfl
  unfold leafReader
  rw [whole]
  exact outputState_wholeOf_false data wf selection pair

/-! ## Kernels of the recovered shape -/

/-- A factor read through the free reader of the output equals the same
factor of the current free state, for every kernel of the recovered shape. -/
theorem lintegral_mul_freeReader_of_shape (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull)
    (N : Kernel (Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence))
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    {H : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence →
      ℝ≥0∞} (hH : Measurable H)
    (state : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence) :
    ∫⁻ output, Q output * H (freeReader data wf selection d output)
        ∂(((Kernel.id : Kernel (Definition73AllEdgeRealAssociatedVariables d
            (Out data wf selection true).incidence)
            (Definition73AllEdgeRealAssociatedVariables d
            (Out data wf selection true).incidence)) ×ₖ N).map
          (recoverOriginalCutPair data wf selection d)) state =
      H state * ∫⁻ output, Q output
        ∂(((Kernel.id : Kernel (Definition73AllEdgeRealAssociatedVariables d
            (Out data wf selection true).incidence)
            (Definition73AllEdgeRealAssociatedVariables d
            (Out data wf selection true).incidence)) ×ₖ N).map
          (recoverOriginalCutPair data wf selection d)) state := by
  have recoverMeasurable := measurable_recoverOriginalCutPair data wf selection (d := d)
  by_cases sFinite : IsSFiniteKernel N
  · have body : Measurable (fun output => Q output * H (freeReader data wf selection d output)) :=
      hQ.mul (hH.comp (measurable_freeReader data wf selection d))
    have bodyRecovered : Measurable (fun pair :
        Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence ×
          Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence =>
        Q (recoverOriginalCutPair data wf selection d pair) *
          H (freeReader data wf selection d (recoverOriginalCutPair data wf selection d pair))) :=
      body.comp recoverMeasurable
    have testRecovered : Measurable (fun pair :
        Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence ×
          Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence =>
        Q (recoverOriginalCutPair data wf selection d pair)) := hQ.comp recoverMeasurable
    rw [Kernel.map_apply _ recoverMeasurable, lintegral_map body recoverMeasurable,
      lintegral_map hQ recoverMeasurable, Kernel.lintegral_id_prod bodyRecovered N state,
      Kernel.lintegral_id_prod testRecovered N state]
    have slice : Measurable (fun leaf => Q (recoverOriginalCutPair data wf selection d
        (state, leaf))) :=
      hQ.comp (recoverMeasurable.comp (measurable_const.prodMk measurable_id))
    refine (lintegral_congr fun leaf => ?_).trans (lintegral_const_mul (H state) slice)
    rw [freeReader_recover_of_full data wf selection d full (state, leaf), mul_comm]
  · rw [Kernel.prod_of_not_isSFiniteKernel_right _ sFinite]
    simp

/-- Every kept step kernel has the recovered shape, by definition. -/
theorem keptStep_kernel_shape {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :
    ∃ N : Kernel (Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence),
      step.kernel full d epsilon =
        ((Kernel.id : Kernel (Definition73AllEdgeRealAssociatedVariables d
          (Out data wf selection true).incidence)
          (Definition73AllEdgeRealAssociatedVariables d
          (Out data wf selection true).incidence)) ×ₖ N).map
          (recoverOriginalCutPair data wf selection d) := by
  cases step with
  | normalThree deletion shape => exact ⟨_, rfl⟩
  | sameSideTwo deletion shape sameSide => exact ⟨_, rfl⟩
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed => exact ⟨_, rfl⟩
  | normalC site kind shape geometry => exact ⟨_, rfl⟩
  | twoC site kind shape side sideShape => exact ⟨_, rfl⟩
  | isolated selection unaffected => exact ⟨_, rfl⟩

/-- **Kept steps read back the free state.** -/
theorem keptStep_lintegral_mul_freeReader {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    {H : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence →
      ℝ≥0∞} (hH : Measurable H)
    (state : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence) :
    ∫⁻ output, Q output * H (freeReader data wf selection d output)
        ∂step.kernel full d epsilon state =
      H state * ∫⁻ output, Q output ∂step.kernel full d epsilon state := by
  obtain ⟨N, shape⟩ := keptStep_kernel_shape step full d epsilon
  rw [shape]
  exact lintegral_mul_freeReader_of_shape data wf selection full N hQ hH state

/-- **`{33B}` steps read back the free state.** -/
theorem twoSidedStepKernel_lintegral_mul_freeReader {data : MoleculeData}
    {wf : data.WellFormed} {selection : Finset data.incidence.Atom} (full : data.IsFull)
    {topEdge : (Out data wf selection false).incidence.Edge}
    {bottomEdge : (Out data wf selection false).incidence.BottomEnd}
    (topFixed : topEdge ∈ (Out data wf selection false).incidence.fixedEndEdges)
    (bottomFixed : bottomEdge.1 ∈ (Out data wf selection false).incidence.fixedEndEdges)
    (kernel : Kernel (PhasePoint d × PhasePoint d)
      (Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence))
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    {H : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence →
      ℝ≥0∞} (hH : Measurable H)
    (state : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence) :
    ∫⁻ output, Q output * H (freeReader data wf selection d output)
        ∂twoSidedStepKernel full topFixed bottomFixed kernel state =
      H state * ∫⁻ output, Q output ∂twoSidedStepKernel full topFixed bottomFixed kernel state :=
  lintegral_mul_freeReader_of_shape data wf selection full _ hQ hH state

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
