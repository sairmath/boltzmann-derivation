module

public import Boltzmann.Estimates.Section14OutgoingMixedNativeTail
public import Boltzmann.Estimates.Prop1217ActualOutgoingMixedNativeJointKernel
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# The original outgoing mixed source on its actual native cut word

The EVERY-fixed original native slice used by the normal and gain bounds
is exactly the free retained-bottom kernel followed by the actual fixed
tail's OWN kernel at the SAME copied tuple. Original tests are recovered
from both complete outputs. The only AE readback used belongs to this
particular free fiber; no independent copied parameter is sampled.
Consumer: mixed33A SAME-Q integration in14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration OrientedOriginalFixedPairVolume
open OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds OutgoingOMixedOriginalMiddleLift
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment TerminalCutSchedule
open GeneralCutRawStateRecovery
open scoped ENNReal ProbabilityTheory
noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- EACH original supplied mixed fixed pair has the literal original
test on the genuine actual free/fixed word. The independently constructed
tail kernel, its full native joint source and its copied input are kept. -/
theorem section14_outgoing_mixed_original_native_word
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).topEdgeAtSlot slot = bond)
    (secondBond : (p G).bottomEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).bottomEdgeAtSlot 0 ∨ edge = (p G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (kind : data.incidence.atomKind G = .O) (epsilon : ℝ) :
    let free := (generalCutOutputData data wf {F} true).incidence
    let fixed := (generalCutOutputData data wf {F} false).incidence
    let wholeP := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic {F} p
    let freeP := generalCutOutputBranchPresentationFamily data wf {F} true wholeP
    let fixedP := generalCutOutputBranchPresentationFamily data wf {F} false wholeP
    let wholeSchedule := originalRankWholeCutSchedule data wf {F} schedule
    let freeSchedule := generalCutOutputSchedule data wf {F} true wholeSchedule
    let fixedSchedule := generalCutOutputSchedule data wf {F} false wholeSchedule
    let chart := fixedPairChart data wf F G p 1 fixedShape d
    let copied := fun originalFixed
      (freeState : Definition73AllEdgeRealAssociatedVariables d free) =>
      generalCutOutputFixedParameters data wf {F} d false
        (generalCutFixedPhaseFromFree data wf {F} d originalFixed
          (definition73RestrictStarPhase d free freeState.1))
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d fixed)
        (Definition73AllEdgeRealAssociatedVariables d fixed),
      IsSFiniteKernel K ∧
      (∀ T : Definition73FixedPhaseConfiguration d fixed ×
          Definition73AllEdgeRealAssociatedVariables d fixed → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d fixed state.1, state)
          ∂fixedSchedule.definition73ScheduledRegularJointMeasure fixedP epsilon) =
          ∫⁻ boundary, ∫⁻ state, T (boundary, state) ∂K boundary ∂volume) ∧
      ∀ (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞), Measurable Q →
        (∫⁻ state, Q state
          ∂schedule.definition73RawBottomBoundaryKernel p epsilon ∘ₘ
            (volume : Measure (PhasePoint d)).map (fun second =>
              (OutgoingOMixedBottomChart.originalBottomTripleChart data wf F G different exhaustive p
                bond bondForm uniqueBond secondBond noEmpty d).symm
                ((chart originalFixed).1, (second, (chart originalFixed).2)))) =
        ∫⁻ freeState, ∫⁻ fixedState,
          Q (recoverOriginalCutPair data wf {F} d (freeState, fixedState))
          ∂K (copied originalFixed freeState)
          ∂retainedFixedBottomKernel freeSchedule freeP epsilon
            (fun _ => (chart originalFixed).1) := by
  intro free fixed wholeP freeP fixedP wholeSchedule freeSchedule fixedSchedule chart copied
  let one := actual_output_atomCount data wf F G different exhaustive true
  let atom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  obtain ⟨K, finite, tailSource, tailLaw⟩ := section14_outgoing_mixed_actual_fixed_tail_joint
    data wf F G different exhaustive p slot bond bondForm uniqueBond firstBond secondBond
    fixedShape noEmpty kind atom fixedSchedule epsilon
  obtain ⟨parent, _finiteParent, parentFiber, parentWord, _parentSource⟩ :=
    q1217_actual_outgoing_mixed_native_joint_kernel data wf F G different exhaustive p slot
      bond bondForm uniqueBond firstBond secondBond fixedShape noEmpty schedule kind epsilon
  refine ⟨K, finite, tailSource, ?_⟩
  intro originalFixed Q measurableQ
  let reader := generalCutJointOutputState (d := d) data wf {F} ∘
    generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F}
  let test := fun pair => Q (recoverOriginalCutPair data wf {F} d pair)
  have hreader : Measurable reader :=
    (measurable_generalCutJointOutputState data wf {F}).comp
      (measurable_generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F} d)
  have htest : Measurable test := measurableQ.comp (measurable_recoverOriginalCutPair data wf {F} d)
  have sameTest (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      Q state = test (reader state) :=
    (congrArg Q (recoverOriginalCutPair_read data wf {F} d state)).symm
  have firstBottom := (actual_output_bottom_shape data wf F G exhaustive noEmpty true atom
    (freeP atom) ((freeP atom).bottomEdgeAtSlot 0)).mpr (Or.inl rfl)
  have firstFixed := (free_output_fixed_iff_bottom_zero data wf F G different p 1 fixedShape atom
    ((freeP atom).bottomEdgeAtSlot 0)).mpr rfl
  let retained : FixedBottomEdge free := ⟨⟨(freeP atom).bottomEdgeAtSlot 0, firstBottom⟩, firstFixed⟩
  calc
    _ = ∫⁻ state, Q state ∂parent originalFixed :=
      congrArg (fun measure : Measure (Definition73AllEdgeRealAssociatedVariables d data.incidence) =>
        ∫⁻ state, Q state ∂measure) (parentFiber originalFixed).symm
    _ = ∫⁻ state, test (reader state) ∂parent originalFixed := lintegral_congr sameTest
    _ = ∫⁻ freeState, ∫⁻ state, test (reader state)
          ∂(p G).definition73RawAtomStateKernel epsilon
            (originalMiddleLift data wf F G different exhaustive p bond bondForm uniqueBond secondBond noEmpty
              (freeP atom) (chart originalFixed) freeState)
          ∂retainedFixedBottomKernel freeSchedule freeP epsilon (fun _ => (chart originalFixed).1) :=
      parentWord (fun state => test (reader state)) (htest.comp hreader) originalFixed
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [retainedFixedBottomKernel_ae_readback freeSchedule
        (generalCutOutputData_wellFormed data wf {F} true).linePathWellFormed freeP epsilon
        (fun _ => (chart originalFixed).1)] with freeState readback
      have cutoff : freeState.1 ((freeP atom).bottomEdgeAtSlot 0) = (chart originalFixed).1 :=
        congrFun readback retained
      have mapped := tailLaw originalFixed freeState cutoff
      exact (lintegral_map htest hreader).symm.trans
        ((congrArg (fun measure : Measure
            (Definition73AllEdgeRealAssociatedVariables d free × Definition73AllEdgeRealAssociatedVariables d fixed) =>
            ∫⁻ pair, test pair ∂measure) mapped).trans
          (lintegral_map htest measurable_prodMk_left))

end
end Boltzmann.HardSphere
