module

public import Boltzmann.Molecule.Definition93OrientedOriginalTopPhaseDisintegration
public import Boltzmann.Molecule.Definition93OrientedOriginalTestNestedSource
public import Boltzmann.Molecule.Definition93OrientedOriginalBoundaryReadback

/-!
# Original boundary-weighted tests in the actual nested cut sources

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The original scheduled joint source retains an arbitrary measurable
nonnegative weight on its literal ALL-fixed reader and an arbitrary
measurable original raw-state test. Native disintegration over the original
retained G top and the actual nested source identity give the explicit
weight on the original fixed-pair chart of (actual F.bottom0, retained G
top). The original test is evaluated on the existing complete recovery
from both actual output states. No product restriction is imposed on Q.

The weight is identified on EVERY original state using the proved literal
free-bottom readback, BEFORE applying the actual source identity. We do
not assert an original-image condition on arbitrary output pairs or infer
an ambient almost-everywhere statement on a singular source. Zero in the
auxiliary supplied tuple only chooses the unused original bottom parameter;
it does not fix the integrated free bottom phase. Both F bottom phases
remain integrated. No every-input mixed-fixed disintegration, normalization,
finite mass, contact support or full (9.26) identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualBoundaryWeightedTest

open Classical MeasureTheory
open RetainedFixedTopDisintegration OrientedOriginalTopComplement
open OrientedOriginalFixedPairVolume OrientedOriginalTopPhaseDisintegration
open OrientedActualNestedCutSource GeneralCutRawStateRecovery OrientedOriginalBoundaryReadback
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- The original ALL-fixed boundary weight becomes the literal original
fixed-pair chart of the actual free first-bottom phase and the retained
G top, under the actual ordered output sources. All lower values, including
infinity, and the SAME arbitrary original raw-state test are retained. -/
theorem lintegral_joint_boundary_weight_actual_nested_sources
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {W : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞}
    (hW : Measurable W)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let chart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    (∫⁻ state, W (definition73RestrictFixedPhase d data.incidence state.1) * Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ retained : PhasePoint d, ∫⁻ freeState,
        let supplied := chart.symm (0, retained)
        let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
          (generalCutFixedPhaseFromFree data wellFormed {F} d supplied
            (definition73RestrictStarPhase d
              (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
        let fixedTop : FixedTopPhase d
            (generalCutOutputData data wellFormed {F} false).incidence :=
          fun edge => parameters ⟨edge.1.1, edge.2⟩
        ∫⁻ fixedState,
          W (chart.symm
              (freeState.1 ((freePresentations freeAtom).bottomEdgeAtSlot 0), retained)) *
            Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
          ∂retainedFixedTopKernel fixedSchedule
            (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
            fixedPresentations epsilon fixedTop
        ∂freeSchedule.definition73ScheduledRegularJointMeasure freePresentations epsilon
        ∂volume := by
  let chart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
  let firstOriginal := (presentations F).bottomEdgeAtSlot 0
  let retainedOriginal := (presentations G).topEdgeAtSlot 1
  let firstFree := (freePresentations freeAtom).bottomEdgeAtSlot 0
  let T : PhasePoint d × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun input => W (chart.symm (input.2.1 firstOriginal, input.1)) * Q input.2
  have hT : Measurable T :=
    (hW.comp (chart.symm.measurable.comp
      (((measurable_pi_apply firstOriginal).comp measurable_snd.fst).prodMk measurable_fst))).mul
      (hQ.comp measurable_snd)
  have boundaryRead (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      chart.symm (state.1 firstOriginal, state.1 retainedOriginal) =
        definition73RestrictFixedPhase d data.incidence state.1 := by
    change chart.symm (chart (definition73RestrictFixedPhase d data.incidence state.1)) = _
    exact chart.symm_apply_apply _
  have originalWeight :
      (∫⁻ state, W (definition73RestrictFixedPhase d data.incidence state.1) * Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, T (state.1 retainedOriginal, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    apply lintegral_congr
    intro state
    dsimp only [T]
    rw [boundaryRead]
  have disintegration := lintegral_joint_retained_top_phase_test data wellFormed F G
    presentations 1 fixed_shape schedule hd he hT
  refine originalWeight.trans (disintegration.trans ?_)
  apply lintegral_congr
  intro retained
  let supplied := chart.symm (0, retained)
  let originalTop : FixedTopPhase d data.incidence :=
    fun edge => supplied ⟨edge.1.1, edge.2⟩
  let fixedG : Definition73FixedEdge data.incidence :=
    ⟨retainedOriginal, (fixed_shape _).mpr (Or.inr rfl)⟩
  have retainedRead : supplied fixedG = retained := by
    have pairRead := congrArg Prod.snd (chart.apply_symm_apply (0, retained))
    change supplied fixedG = retained at pairRead
    exact pairRead
  have originalTopRead : originalTop = fun _ : FixedTopEdge data.incidence => retained := by
    funext edge
    have same : (⟨edge.1.1, edge.2⟩ : Definition73FixedEdge data.incidence) = fixedG := by
      apply Subtype.ext
      exact fixedTopEdge_val_eq data wellFormed F G presentations 1 fixed_shape edge
    change supplied ⟨edge.1.1, edge.2⟩ = retained
    rw [same]
    exact retainedRead
  let P : (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} true).incidence) ×
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} false).incidence) → ℝ≥0∞ :=
    fun pair => W (chart.symm (pair.1.1 firstFree, retained)) *
      Q (recoverOriginalCutPair data wellFormed {F} d pair)
  have hP : Measurable P :=
    (hW.comp (chart.symm.measurable.comp
      (((measurable_pi_apply firstFree).comp measurable_fst.fst).prodMk measurable_const))).mul
      (hQ.comp (measurable_recoverOriginalCutPair data wellFormed {F} d))
  have nested := lintegral_retainedFixedTop_actual_nested_cut_sources data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule hd he supplied hP
  change (∫⁻ state, P (generalCutJointOutputState data wellFormed {F}
      (generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic {F} state))
      ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed presentations epsilon
        originalTop) = _ at nested
  rw [originalTopRead] at nested
  have pullback (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      P (generalCutJointOutputState data wellFormed {F}
        (generalCutOriginalState wellFormed.linePathWellFormed
          wellFormed.parentAcyclic {F} state)) = T (retained, state) := by
    dsimp only [P, T]
    rw [recoverOriginalCutPair_read]
    have firstRead := actual_free_bottom_zero_original data wellFormed F
      presentations bond uniqueBond state
    change (generalCutJointOutputState data wellFormed {F}
      (generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic {F} state)).1.1 firstFree = state.1 firstOriginal at firstRead
    rw [firstRead]
  have transported :
      (∫⁻ state, T (retained, state)
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed presentations epsilon
          (fun _ : FixedTopEdge data.incidence => retained)) =
      ∫⁻ state, P (generalCutJointOutputState data wellFormed {F}
        (generalCutOriginalState wellFormed.linePathWellFormed
          wellFormed.parentAcyclic {F} state))
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed presentations epsilon
          (fun _ : FixedTopEdge data.incidence => retained) := by
    apply lintegral_congr
    intro state
    exact (pullback state).symm
  exact transported.trans nested

end

end Boltzmann.Molecule.OrientedActualBoundaryWeightedTest
