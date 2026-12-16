module

public import Boltzmann.Molecule.ActualTerminalOriginalResidualRow
public import Boltzmann.Molecule.ActualGroupedRootPrefix
public import Boltzmann.Molecule.OriginalMaskedRadialFactor

/-!
# Original radial and printed-flux factors at every native ROOT input

The simultaneous positive-profile consumer needs a termwise incoming-pair
readback before any contact limit. Propagate the actual tree-consumed
equations through each cut, and compose the existing same-order phase-pair
identities with actual output and complete-component restriction. The
original grouped-root reader supplies those equations pointwise.

No incoming factor is inferred from an aggregate product identity, and
no regular-contact premise is imported at positive residuals. The final
application extracts the native radial/printed-flux factor from the SAME
original density at any explicit mask, including an extraction union.
Both original Bool vector factors, all other original factors, the fixed
tuple, full signed clocks, epsilon, and Q remain in the exact C2055
remainder. This is not a contact-source or profile-limit identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOriginalNativeRadialFlux

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact ActualComponentProfileDensity ActualComponentCarrierPartition
open ActualTerminalAtomPartition ActualTreeConsumedMasks ActualTerminalConsumedMask
open ActualTerminalClassStarSource ActualTerminalOriginalResidualRow ActualGroupedRootPrefix
open ActualMaskedBranchRemainder GeneralCutFreeFixedParameters
open MaskedVectorRemainder OriginalMaskedRadialFactor
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.OriginalChainBranchResidual
open scoped ENNReal

noncomputable section

private theorem child_consumedEquations
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) {d : ℕ}
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed selection d state.1)
    (mask : Finset ((generalCutOutputData data wf selection side).incidence.Atom × Bool))
    (zero : ∀ coordinate ∈ childMaskLift data wf selection side mask,
      branchPrintedResidual presentations epsilon state coordinate = 0) :
    ∀ coordinate ∈ mask,
      branchPrintedResidual
        (generalCutOutputBranchPresentationFamily data wf selection side
          (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
            wf.parentAcyclic selection presentations)) epsilon
        (generalCutOutputState data wf selection side
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state))
        coordinate = 0 := by
  intro coordinate member
  have residual :=
    (generalCutOutput_literalPrintedResidual data wf selection side
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations) epsilon
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)
      coordinate.1).trans
      (generalCutOriginal_literalPrintedResidual wf.linePathWellFormed wf.parentAcyclic
        selection presentations epsilon state diagonal
        (generalCutOutputAtomEquiv data wf selection side coordinate.1).val)
  have lifted := zero
    ((generalCutOutputAtomEquiv data wf selection side coordinate.1).val, coordinate.2)
    (Finset.mem_image.mpr ⟨coordinate, member, rfl⟩)
  simpa only [branchPrintedResidual, residual] using lifted

private theorem terminal_incomingPhasePair_eq_original_of_consumed
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence),
      (∀ coordinate ∈ treeConsumedMask tree presentations,
        branchPrintedResidual presentations epsilon
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
          coordinate = 0) →
      ∀ (terminal : TerminalComponent tree)
        (atom : (terminalData tree terminal).incidence.Atom),
        (terminalPresentations tree presentations terminal atom).incomingPhasePair
            (terminalState tree d originalFixed input terminal).1 =
          (presentations (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)).incomingPhasePair
            (definition73GlueFixedPhase d data.incidence originalFixed input.1) := by
  induction tree with
  | leaf data wf =>
      intro presentations epsilon originalFixed input _ terminal atom
      have pairs := (ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wf {terminal}).targetAtomBranchPresentation_phasePairs
          (presentations (atomSigmaEquiv data wf ⟨terminal, atom⟩))
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
      have stateEq := pullback_glue data wf d originalFixed input terminal
      have incoming := congrArg (fun state =>
        (componentPresentations data wf presentations terminal atom).incomingPhasePair state.1) stateEq
      exact incoming.symm.trans pairs.1
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro presentations epsilon originalFixed input consumed terminal atom
      let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      let wholeState := generalCutOriginalState wf.linePathWellFormed
        wf.parentAcyclic selection state
      let freePresentations := generalCutOutputBranchPresentationFamily data wf selection true whole
      let fixedPresentations := generalCutOutputBranchPresentationFamily data wf selection false whole
      let chart := generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input
      let freeFixed := generalCutFreeFixedParameters data wf selection d originalFixed
      let fixedFixed := generalCutOutputFixedParameters data wf selection d false
        (generalCutAnchoredParameters data wf selection d originalFixed chart.1)
      let freeState : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf selection true).incidence :=
        (definition73GlueFixedPhase d
          (generalCutOutputData data wf selection true).incidence freeFixed chart.1.1, chart.1.2)
      let fixedState : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf selection false).incidence :=
        (definition73GlueFixedPhase d
          (generalCutOutputData data wf selection false).incidence fixedFixed chart.2.1, chart.2.2)
      have parentZero : ∀ coordinate ∈
          actualConsumedMask wf.linePathWellFormed presentations selection,
          branchPrintedResidual presentations epsilon state coordinate = 0 := by
        intro coordinate member
        exact consumed coordinate (Finset.mem_union_left _ (Finset.mem_union_left _ member))
      have diagonal := (actualConsumedEquations_iff_originalAffectedBondDiagonal
        wf.linePathWellFormed presentations selection epsilon state).mp parentZero
      have readFree : generalCutOutputState data wf selection true wholeState = freeState := by
        change generalCutOutputState data wf selection true
          (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d
            (definition73GlueFixedPhase d data.incidence originalFixed input.1), input.2) = _
        rw [generalCutAnchoredOutputState_eq_phaseReader data wf selection d originalFixed input true]
        simp only [freeState, freeFixed, chart, generalCutOutputParameterizedState,
          generalCutOutputIntegratedInput, generalCutWholeOutputMeasurableEquiv_original,
          generalCutOutputFixedParameters_anchored_free]
      have readFixed : generalCutOutputState data wf selection false wholeState = fixedState := by
        change generalCutOutputState data wf selection false
          (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d
            (definition73GlueFixedPhase d data.incidence originalFixed input.1), input.2) = _
        rw [generalCutAnchoredOutputState_eq_phaseReader data wf selection d originalFixed input false]
        simp only [fixedState, fixedFixed, chart, generalCutOutputParameterizedState,
          generalCutOutputIntegratedInput, generalCutWholeOutputMeasurableEquiv_original]
      have freeZero : ∀ coordinate ∈ treeConsumedMask free freePresentations,
          branchPrintedResidual freePresentations epsilon freeState coordinate = 0 := by
        rw [← readFree]
        apply child_consumedEquations data wf selection true presentations epsilon state diagonal
        intro coordinate member
        exact consumed coordinate (Finset.mem_union_left _ (Finset.mem_union_right _ member))
      have fixedZero : ∀ coordinate ∈ treeConsumedMask fixed fixedPresentations,
          branchPrintedResidual fixedPresentations epsilon fixedState coordinate = 0 := by
        rw [← readFixed]
        apply child_consumedEquations data wf selection false presentations epsilon state diagonal
        intro coordinate member
        exact consumed coordinate (Finset.mem_union_right _ member)
      cases terminal with
      | inl terminal =>
          change (terminalPresentations free freePresentations terminal atom).incomingPhasePair
            (terminalState (.cut selection free fixed) d originalFixed input (Sum.inl terminal)).1 = _
          rw [terminalState_inl]
          have recursive := ihFree freePresentations epsilon freeFixed chart.1 freeZero terminal atom
          have localRead := (generalCutOutput_phasePairs data wf selection true whole wholeState
            (terminalAtomSigmaEquiv free ⟨terminal, atom⟩)).1.trans
            (generalCutOriginalBranchPresentation_phasePairs wf.linePathWellFormed wf.parentAcyclic
              selection (presentations (generalCutOutputAtomEquiv data wf selection true
                (terminalAtomSigmaEquiv free ⟨terminal, atom⟩)).val) state.1 diagonal).1
          rw [readFree] at localRead
          exact recursive.trans localRead
      | inr terminal =>
          change (terminalPresentations fixed fixedPresentations terminal atom).incomingPhasePair
            (terminalState (.cut selection free fixed) d originalFixed input (Sum.inr terminal)).1 = _
          rw [terminalState_inr]
          have recursive := ihFixed fixedPresentations epsilon fixedFixed chart.2 fixedZero terminal atom
          have localRead := (generalCutOutput_phasePairs data wf selection false whole wholeState
            (terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩)).1.trans
            (generalCutOriginalBranchPresentation_phasePairs wf.linePathWellFormed wf.parentAcyclic
              selection (presentations (generalCutOutputAtomEquiv data wf selection false
                (terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩)).val) state.1 diagonal).1
          rw [readFixed] at localRead
          exact recursive.trans localRead

/-- SAME ordered incoming pair and literal signed clock at every actual
ROOT input, including arbitrary positive-profile residual tuples. The
tree-consumed equations are discharged internally, not supplied as an
alignment or regular-contact premise. -/
theorem root_terminal_incoming_and_clock_eq_original
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (roots : RootBlocks tree d) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom) :
    let originalAtom := terminalAtomSigmaEquiv tree ⟨terminal, atom⟩
    let native := terminalState tree d fixed
      (starReader tree d (rootBlockReader tree d roots), times) terminal
    native.2 atom = times originalAtom ∧
      (terminalPresentations tree presentations terminal atom).incomingPhasePair native.1 =
        (presentations originalAtom).incomingPhasePair
          (allEdgeReader tree d fixed (rootBlockReader tree d roots)) := by
  dsimp only
  refine ⟨clock_readback tree d
    (starReader tree d (rootBlockReader tree d roots), times) terminal atom, ?_⟩
  exact terminal_incomingPhasePair_eq_original_of_consumed tree d presentations 0 fixed
    (starReader tree d (rootBlockReader tree d roots), times)
    (rootBlockReader_consumedEquations tree d presentations roots fixed 0 times) terminal atom

/-- The genuine original masked density has the actual terminal radial
and printed-flux factor at every ROOT input. The explicit mask is arbitrary
and remains on the SAME original finite-erase remainder; no new consumed
mask, new source, incoming alignment, or contact premise is introduced. -/
theorem maskedRemainderDensity_eq_native_radial_flux_mul_remaining
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (roots : RootBlocks tree d) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ) (epsilon : ℝ)
    (mask : Finset (data.incidence.Atom × Bool))
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom) :
    let originalAtom := terminalAtomSigmaEquiv tree ⟨terminal, atom⟩
    let original := (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
    let native := terminalState tree d fixed
      (starReader tree d (rootBlockReader tree d roots), times) terminal
    maskedRemainderDensity presentations epsilon mask vectors radial Q original =
      radial originalAtom
          (definition73AllEdgeLiteralPrintedResidual
            (terminalPresentations tree presentations terminal) epsilon native atom).2 *
        definition73IncomingFlux epsilon
          (native.2 atom, (terminalPresentations tree presentations terminal atom).incomingPhasePair
            native.1) *
        remainingAfterRadialFlux presentations epsilon mask vectors radial originalAtom Q original := by
  dsimp only
  have consumed := rootBlockReader_consumedEquations tree d presentations roots fixed epsilon times
  have residual := terminal_literalPrintedResidual_eq_original tree d presentations epsilon fixed
    (starReader tree d (rootBlockReader tree d roots), times) consumed terminal atom
  have scalar :
      (definition73AllEdgeLiteralPrintedResidual
        (terminalPresentations tree presentations terminal) epsilon
        (terminalState tree d fixed (starReader tree d (rootBlockReader tree d roots), times)
          terminal) atom).2 =
      (definition73AllEdgeLiteralPrintedResidual presentations epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
        (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)).2 :=
    congrArg (fun row : Definition73LocalPhaseTimeOutput d => row.2) residual
  have readback := root_terminal_incoming_and_clock_eq_original tree d presentations roots
    fixed times terminal atom
  have flux := congrArg₂
    (fun (time : ℝ) (pair : PhasePoint d × PhasePoint d) =>
      definition73IncomingFlux epsilon (time, pair)) readback.1 readback.2
  rw [maskedRemainderDensity_eq_radial_flux_mul_remaining presentations epsilon mask vectors radial
    (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) Q
    (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)]
  rw [scalar, flux]

end
end Boltzmann.Molecule.ActualOriginalNativeRadialFlux
