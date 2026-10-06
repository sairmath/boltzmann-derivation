module

public import Boltzmann.Molecule.Definition93OrientedActualBoundaryWeightedTest
public import Boltzmann.Molecule.Definition812GeneralCutActualFixedIntegralMeasurable
public import Boltzmann.Molecule.Definition93OrientedActualFreeBottomJointTest
public import Boltzmann.Molecule.Definition93OrientedAnchoredFixedSourceIndependence

/-!
# Native ALL-fixed volume in the actual boundary-weighted cut identity

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The original joint boundary-weighted test becomes native volume on the
literal original ALL-fixed carrier, followed by the actual F retained
fixed-BOTTOM source and the actual G retained-TOP source. G's boundary is
the existing anchored tuple of the SAME F state and original fixed tuple.
The unchanged original test uses the complete measurable cut recovery.

The actual F joint-test disintegration supplies its first-bottom phase.
The proved independence of G's unused original bottom parameter replaces
the auxiliary zero by that phase. Joint measurability follows from the
actual kernels; Tonelli is used only for the two native phase volumes.
The existing original fixed-pair chart then has scalar exactly one.

This is a weighted JOINT-measure identity, not an every-input original
mixed-fixed fiber identity or a finite-kernel uniqueness assertion. No
source/alignment law, AE support, finite weight, finite mass, normalization
or product-test assumption is added. Original fixed flags, all phases,
signed clocks and both C/O kinds remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFixedBoundaryDisintegration

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open OrientedOriginalFixedPairVolume OrientedActualBoundaryWeightedTest
open OrientedActualNestedBoundaryMeasurable OrientedActualFreeBottomJointTest
open OrientedAnchoredFixedSourceIndependence GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The original weighted fixed-boundary marginal is expressed against
native original fixed volume and the two ACTUAL dependent output sources.
This preserves arbitrary measurable nonnegative W and original Q, without
asserting uniqueness or equality of every original mixed-fixed fiber. -/
theorem lintegral_joint_boundary_weight_eq_fixed_boundary_nested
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
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let firstFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    (∫⁻ state, W (definition73RestrictFixedPhase d data.incidence state.1) * Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ originalFixed : Definition73FixedPhaseConfiguration d data.incidence,
        W originalFixed *
          (∫⁻ freeState,
            let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
              (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
                (definition73RestrictStarPhase d
                  (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
            let fixedTop : FixedTopPhase d
                (generalCutOutputData data wellFormed {F} false).incidence :=
              fun edge => parameters ⟨edge.1.1, edge.2⟩
            ∫⁻ fixedState,
              Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
              ∂retainedFixedTopKernel fixedSchedule
                (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
                fixedPresentations epsilon fixedTop
            ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
              (fun _ => originalFixed firstFixed)) ∂volume := by
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
  let chart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
  let firstFree := (freePresentations freeAtom).bottomEdgeAtSlot 0
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let retainedFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  let top := fun (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free)
      (edge : FixedTopEdge Fixed) =>
    generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1)) ⟨edge.1.1, edge.2⟩
  let fixedSource := fun originalFixed freeState =>
    retainedFixedTopKernel fixedSchedule
      (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
      fixedPresentations epsilon (top originalFixed freeState)
  let H := fun input : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d Free =>
    ∫⁻ fixedState, Q (recoverOriginalCutPair data wellFormed {F} d (input.2, fixedState))
      ∂fixedSource input.1 input.2
  have hH : Measurable H := measurable_lintegral_actual_fixed_output_original_test
    data wellFormed {F} presentations fixedSchedule epsilon hQ
  have hH_section (originalFixed : Definition73FixedPhaseConfiguration d data.incidence) :
      Measurable (fun freeState => H (originalFixed, freeState)) :=
    hH.comp (measurable_prodMk_left (x := originalFixed))
  have hQ_section (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
      Measurable (fun fixedState : Definition73AllEdgeRealAssociatedVariables d Fixed =>
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))) :=
    hQ.comp ((measurable_recoverOriginalCutPair data wellFormed {F} d).comp
      (measurable_prodMk_left (x := freeState)))
  let freeKernel := retainedFixedBottomKernel (d := d) freeSchedule freePresentations epsilon
  letI : IsSFiniteKernel freeKernel :=
    isSFiniteKernel_retainedFixedBottomKernel freeSchedule freePresentations epsilon
  let bottom := fun (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (_ : FixedBottomEdge Free) => originalFixed firstFixed
  have hBottom : Measurable bottom := by
    apply measurable_pi_lambda
    intro _edge
    exact measurable_pi_apply firstFixed
  let conditionalFree := freeKernel.comap bottom hBottom
  letI : IsSFiniteKernel conditionalFree := by
    dsimp only [conditionalFree]
    infer_instance
  let J := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ freeState, H (originalFixed, freeState)
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
        (fun _ => originalFixed firstFixed)
  have hJ : Measurable J := hH.lintegral_kernel_prod_right' (κ := conditionalFree)
  let K := fun originalFixed => W originalFixed * J originalFixed
  have hK : Measurable K := hW.mul hJ
  have pairFirst (first retained : PhasePoint d) :
      chart.symm (first, retained) firstFixed = first := by
    have read := congrArg Prod.fst (chart.apply_symm_apply (first, retained))
    change chart.symm (first, retained) firstFixed = first at read
    exact read
  have pairRetained (first retained : PhasePoint d) :
      chart.symm (first, retained) retainedFixed = retained := by
    have read := congrArg Prod.snd (chart.apply_symm_apply (first, retained))
    change chart.symm (first, retained) retainedFixed = retained at read
    exact read
  have independent (first retained : PhasePoint d)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
      H (chart.symm (0, retained), freeState) =
        H (chart.symm (first, retained), freeState) := by
    have agree := (pairRetained 0 retained).trans (pairRetained first retained).symm
    have law := retainedFixedTop_anchored_eq_of_original_top_agree data wellFormed
      F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
      fixed_shape noEmpty schedule epsilon (chart.symm (0, retained))
      (chart.symm (first, retained)) agree freeState
    change fixedSource (chart.symm (0, retained)) freeState =
      fixedSource (chart.symm (first, retained)) freeState at law
    dsimp only [H]
    rw [law]
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have source := lintegral_joint_boundary_weight_actual_nested_sources data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule hd he hW hQ
  change (∫⁻ state, W (definition73RestrictFixedPhase d data.incidence state.1) * Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ originalFixed, K originalFixed ∂volume
  refine source.trans ?_
  calc
    _ = ∫⁻ retained : PhasePoint d, ∫⁻ first : PhasePoint d,
        K (chart.symm (first, retained)) ∂volume ∂volume := by
      apply lintegral_congr
      intro retained
      let test := fun input : PhasePoint d × Definition73AllEdgeRealAssociatedVariables d Free =>
        W (chart.symm (input.1, retained)) * H (chart.symm (0, retained), input.2)
      have hTest : Measurable test :=
        (hW.comp (chart.symm.measurable.comp
          (measurable_fst.prodMk measurable_const))).mul
          (hH.comp (measurable_const.prodMk measurable_snd))
      have freeLaw := lintegral_actualFreeJoint_bottom_phase_test data wellFormed F G
        different presentations 1 fixed_shape freeSchedule epsilon hTest
      calc
        _ = ∫⁻ freeState, test (freeState.1 firstFree, freeState)
            ∂freeSchedule.definition73ScheduledRegularJointMeasure freePresentations epsilon := by
          apply lintegral_congr
          intro freeState
          exact lintegral_const_mul _ (hQ_section freeState)
        _ = ∫⁻ first : PhasePoint d, ∫⁻ freeState, test (first, freeState)
            ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => first)
            ∂volume := freeLaw
        _ = _ := by
          apply lintegral_congr
          intro first
          calc
            _ = ∫⁻ freeState,
                W (chart.symm (first, retained)) * H (chart.symm (first, retained), freeState)
                ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
                  (fun _ => first) := by
              apply lintegral_congr
              intro freeState
              exact congrArg (fun value => W (chart.symm (first, retained)) * value)
                (independent first retained freeState)
            _ = W (chart.symm (first, retained)) *
                (∫⁻ freeState, H (chart.symm (first, retained), freeState)
                  ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
                    (fun _ => first)) :=
              lintegral_const_mul _ (hH_section (chart.symm (first, retained)))
            _ = K (chart.symm (first, retained)) := by
              dsimp only [K, J]
              rw [pairFirst]
    _ = ∫⁻ pair : PhasePoint d × PhasePoint d, K (chart.symm pair)
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
      (lintegral_prod_symm _ (hK.comp chart.symm.measurable).aemeasurable).symm
    _ = _ :=
      (MeasurePreserving.lintegral_map_equiv K chart.symm
        ((measurePreserving_fixedPairChart data wellFormed F G presentations 1 fixed_shape d).symm
          chart)).symm

end

end Boltzmann.Molecule.OrientedActualFixedBoundaryDisintegration
