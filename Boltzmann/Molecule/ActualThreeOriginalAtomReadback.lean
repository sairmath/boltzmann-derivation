module

public import Boltzmann.Molecule.ActualCutTreeRegularContact
public import Boltzmann.Molecule.ActualTerminalAtomPartition

/-!
# Original scheduled atom data at an actual terminal contact

The actual `{3}` angular consumer needs the original scheduled O atom's
ordered incoming pair, outgoing pair and signed clock at the SAME terminal.
Compose the existing one-cut phase-pair identity and exact output/component
pullbacks. The affected diagonal is supplied by genuine original regular
contact; it is not postulated for an unrelated ambient source.

The public pointwise theorem keeps original fixed/star coordinates and
actual terminal charts. The source-AE consumer uses the existing original
scheduled regular joint measure, simultaneously at every terminal atom.
It does not identify a measure from support or replace an ancestor law by
independent terminal volume. The actual `{3}` geometry and grouped root
classification remain the consumers of this literal atom readback.

Ignored draft: ROOT alone compiles and promotes it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThreeOriginalAtomReadback

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualComponentProfileDensity ActualComponentCarrierPartition
open ActualTerminalAtomPartition ActualCutTreeRegularContact
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutPhaseVolume
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction

noncomputable section

/-- The literal original atom has the same kind independently of source
mass. This supplies the scheduled O input even for a zero regular fiber. -/
theorem terminalAtomSigmaEquiv_kind
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      data.incidence.atomKind (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) =
        (terminalData tree terminal).incidence.atomKind atom := by
  induction tree with
  | leaf data wf =>
      intro terminal atom
      exact atomSigmaEquiv_kind data wf terminal atom
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal atom
      cases terminal with
      | inl terminal =>
          exact (generalCutOutput_atomKind data wf selection true
            (terminalAtomSigmaEquiv free ⟨terminal, atom⟩)).symm.trans
              (ihFree terminal atom)
      | inr terminal =>
          exact (generalCutOutput_atomKind data wf selection false
            (terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩)).symm.trans
              (ihFixed terminal atom)

private theorem one_cut_readback
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (regular : ∀ atom : data.incidence.Atom,
      (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (side : Bool) :
    let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
      wf.parentAcyclic selection presentations
    let child := generalCutOutputBranchPresentationFamily data wf selection side whole
    let state := generalCutOutputParameterizedState data wf selection d side
      (generalCutAnchoredParameters data wf selection d originalFixed
        (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1)
      (generalCutOutputIntegratedInput data wf selection d side
        (generalCutRealAssociatedMeasurableEquiv wf.linePathWellFormed
          wf.parentAcyclic selection d input))
    ∀ atom : (generalCutOutputData data wf selection side).incidence.Atom,
      let original := (generalCutOutputAtomEquiv data wf selection side atom).val
      state ∈ (child atom).definition73RegularContactStateSet epsilon ∧
      (generalCutOutputData data wf selection side).incidence.atomKind atom =
        data.incidence.atomKind original ∧
      state.2 atom = input.2 original ∧
      (child atom).incomingPhasePair state.1 =
        (presentations original).incomingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1) ∧
      (child atom).outgoingPhasePair state.1 =
        (presentations original).outgoingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1) := by
  dsimp only
  intro atom
  let originalState : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection presentations
  let wholeState := generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic
    selection originalState
  have anchored := generalCutAnchoredOutputState_eq_phaseReader data wf selection d
    originalFixed input side
  have diagonal := originalAffectedBondDiagonal_of_regularContact
    wf.linePathWellFormed selection d presentations epsilon originalState regular
  have sourcePairs := generalCutOriginalBranchPresentation_phasePairs
    wf.linePathWellFormed wf.parentAcyclic selection
    (presentations (generalCutOutputAtomEquiv data wf selection side atom).val)
    originalState.1 diagonal
  have outputPairs := generalCutOutput_phasePairs data wf selection side whole wholeState atom
  have wholeContact := generalCutOriginalState_regularContact wf.linePathWellFormed
    wf.parentAcyclic selection d presentations epsilon originalState regular
  have outputContact :=
    ((generalCutOutputRealization data wf selection side).definition73RegularContactStateSet_pullback_iff
      (generalCutOutputBranchPresentationFamily data wf selection side whole atom)
      (whole (generalCutOutputAtomEquiv data wf selection side atom).val)
      wholeState epsilon).mpr (wholeContact _)
  rw [← anchored]
  refine ⟨outputContact, generalCutOutput_atomKind data wf selection side atom, rfl, ?_, ?_⟩
  · exact outputPairs.1.trans sourcePairs.1
  · exact outputPairs.2.trans sourcePairs.2

/-- The actual terminal atom reads the SAME original ordered incoming and
outgoing phase pairs and signed clock on genuine original regular contact.
The original atom is the existing literal terminalAtomSigmaEquiv, and both
C/O kinds are retained. No presentation or phase-alignment premise is added. -/
theorem terminal_atom_readback_of_regular
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
      (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence),
      (∀ atom : data.incidence.Atom,
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
          (presentations atom).definition73RegularContactStateSet epsilon) →
      ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
        let original := terminalAtomSigmaEquiv tree ⟨terminal, atom⟩
        let state := terminalState tree d originalFixed input terminal
        let presentation := terminalPresentations tree presentations terminal atom
        (terminalData tree terminal).incidence.atomKind atom = data.incidence.atomKind original ∧
        state.2 atom = input.2 original ∧
        presentation.incomingPhasePair state.1 =
          (presentations original).incomingPhasePair
            (definition73GlueFixedPhase d data.incidence originalFixed input.1) ∧
        presentation.outgoingPhasePair state.1 =
          (presentations original).outgoingPhasePair
            (definition73GlueFixedPhase d data.incidence originalFixed input.1) := by
  induction tree with
  | leaf data wf =>
      intro presentations epsilon originalFixed input _regular terminal atom
      have pairs := (ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wf {terminal}).targetAtomBranchPresentation_phasePairs
          (presentations (atomSigmaEquiv data wf ⟨terminal, atom⟩))
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
      have stateEq := pullback_glue data wf d originalFixed input terminal
      have incoming := congrArg (fun state =>
        (componentPresentations data wf presentations terminal atom).incomingPhasePair state.1) stateEq
      have outgoing := congrArg (fun state =>
        (componentPresentations data wf presentations terminal atom).outgoingPhasePair state.1) stateEq
      refine ⟨(atomSigmaEquiv_kind data wf terminal atom).symm, ?_,
        incoming.symm.trans pairs.1, outgoing.symm.trans pairs.2⟩
      exact terminalMeasurableEquiv_leaf_time data wf d input terminal atom
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro presentations epsilon originalFixed input regular terminal atom
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      cases terminal with
      | inl terminal =>
          have childRegular : ∀ childAtom,
              (definition73GlueFixedPhase d (generalCutOutputData data wf selection true).incidence
                (generalCutFreeFixedParameters data wf selection d originalFixed)
                (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1.1,
                (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1.2) ∈
              (generalCutOutputBranchPresentationFamily data wf selection true whole childAtom).definition73RegularContactStateSet
                epsilon := by
            intro childAtom
            have contact := (one_cut_readback data wf selection d presentations epsilon
              originalFixed input regular true childAtom).1
            simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
              generalCutWholeOutputMeasurableEquiv_original,
              generalCutOutputFixedParameters_anchored_free] using contact
          have recursive := ihFree
            (generalCutOutputBranchPresentationFamily data wf selection true whole) epsilon
            (generalCutFreeFixedParameters data wf selection d originalFixed)
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1
            childRegular terminal atom
          have localRead := one_cut_readback data wf selection d presentations epsilon
            originalFixed input regular true (terminalAtomSigmaEquiv free ⟨terminal, atom⟩)
          simp only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
            generalCutWholeOutputMeasurableEquiv_original,
            generalCutOutputFixedParameters_anchored_free] at localRead
          exact ⟨recursive.1.trans localRead.2.1,
            recursive.2.1.trans localRead.2.2.1,
            recursive.2.2.1.trans localRead.2.2.2.1,
            recursive.2.2.2.trans localRead.2.2.2.2⟩
      | inr terminal =>
          have childRegular : ∀ childAtom,
              (definition73GlueFixedPhase d (generalCutOutputData data wf selection false).incidence
                (generalCutOutputFixedParameters data wf selection d false
                  (generalCutAnchoredParameters data wf selection d originalFixed
                    (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1))
                (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).2.1,
                (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).2.2) ∈
              (generalCutOutputBranchPresentationFamily data wf selection false whole childAtom).definition73RegularContactStateSet
                epsilon := by
            intro childAtom
            have contact := (one_cut_readback data wf selection d presentations epsilon
              originalFixed input regular false childAtom).1
            simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
              generalCutWholeOutputMeasurableEquiv_original] using contact
          have recursive := ihFixed
            (generalCutOutputBranchPresentationFamily data wf selection false whole) epsilon
            (generalCutOutputFixedParameters data wf selection d false
              (generalCutAnchoredParameters data wf selection d originalFixed
                (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1))
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).2
            childRegular terminal atom
          have localRead := one_cut_readback data wf selection d presentations epsilon
            originalFixed input regular false (terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩)
          simp only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
            generalCutWholeOutputMeasurableEquiv_original] at localRead
          dsimp only
          rw [terminalState_inr]
          exact ⟨recursive.1.trans localRead.2.1,
            recursive.2.1.trans localRead.2.2.1,
            recursive.2.2.1.trans localRead.2.2.2.1,
            recursive.2.2.2.trans localRead.2.2.2.2⟩

/-- The true original regular joint law supplies the pointwise contact
premise simultaneously for every actual terminal and atom. The original
fixed tuple is its own restriction, not independent fixed volume. -/
theorem ae_scheduledRegularJointMeasure_terminal_atom_readback
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ source ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
        let original := terminalAtomSigmaEquiv tree ⟨terminal, atom⟩
        let state := terminalState tree d
          (definition73RestrictFixedPhase d data.incidence source.1)
          (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal
        let presentation := terminalPresentations tree presentations terminal atom
        (terminalData tree terminal).incidence.atomKind atom = data.incidence.atomKind original ∧
        state.2 atom = source.2 original ∧
        presentation.incomingPhasePair state.1 = (presentations original).incomingPhasePair source.1 ∧
        presentation.outgoingPhasePair state.1 = (presentations original).outgoingPhasePair source.1 := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    wf.linePathWellFormed presentations epsilon] with source regular
  have reconstructed : definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence source.1)
      (definition73RestrictStarPhase d data.incidence source.1) = source.1 := by
    exact congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence
        (definition73RestrictFixedPhase d data.incidence source.1)).apply_symm_apply
          ⟨source.1, fun _ => rfl⟩)
  have actualRegular : ∀ atom : data.incidence.Atom,
      (definition73GlueFixedPhase d data.incidence
        (definition73RestrictFixedPhase d data.incidence source.1)
        (definition73RestrictStarPhase d data.incidence source.1), source.2) ∈
        (presentations atom).definition73RegularContactStateSet epsilon := by
    simpa only [reconstructed] using regular
  intro terminal atom
  simpa only [reconstructed] using terminal_atom_readback_of_regular tree d
    presentations epsilon (definition73RestrictFixedPhase d data.incidence source.1)
    (definition73RestrictStarPhase d data.incidence source.1, source.2)
    actualRegular terminal atom

end

end Boltzmann.Molecule.ActualThreeOriginalAtomReadback
