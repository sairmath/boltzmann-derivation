module

public import Boltzmann.Molecule.ActualTerminalSourceFactors
public import Boltzmann.Molecule.ActualTerminalAtomPartition

/-!
# One literal original residual row at every actual terminal atom

Follow the actual free and fixed children and final complete-component
restriction, transporting the residual at ONE actual atom at each step.
The proof uses the actual consumed equations to obtain each cut's existing
bond diagonal. It does not infer a termwise identity from a product of
profiles, or identify compressed terminal ends with adjacent original ends.

Both ordered vector branches and the single radius-minus-epsilon residual
are retained. Projecting a Bool branch keeps the SAME original atom and
Bool. At every native root input this branch is an actual consumed zero
or exactly one retained original row. The original independent chain
source supplies the same statement on its OWN simultaneous AE set, before
all original fixed phases, real epsilon and signed clocks.

This removes the residual-row alignment premise, not the subsequent
partner-coordinate integration, contact-law identification or complete
ordered native composition. No regular-contact or ambient-AE premise is
used. The actual integral consumers below use this termwise source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalOriginalResidualRow

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact ActualComponentProfileDensity
open ActualTerminalAtomPartition ActualTreeConsumedMasks ActualTerminalConsumedMask
open ActualTerminalClassStarSource GeneralCutFreeFixedParameters
open ActualMaskedBranchRemainder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.OriginalChainBranchResidual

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

/-- Literal per-atom transport through both actual child sides and complete
components. The consumed equations are the actual tree invariant, not a
supplied terminal/original row alignment or a regular-contact assumption. -/
theorem terminal_literalPrintedResidual_eq_original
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
        definition73AllEdgeLiteralPrintedResidual
            (terminalPresentations tree presentations terminal) epsilon
            (terminalState tree d originalFixed input terminal) atom =
          definition73AllEdgeLiteralPrintedResidual presentations epsilon
            (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
            (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) := by
  induction tree with
  | leaf data wf =>
      intro presentations epsilon originalFixed input _ terminal atom
      have stateEq := pullback_glue data wf d originalFixed input terminal
      have readback := congrArg (fun state => definition73AllEdgeLiteralPrintedResidual
        (componentPresentations data wf presentations terminal) epsilon state atom) stateEq
      exact readback.symm.trans (componentResidual_eq data wf presentations epsilon
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
        terminal atom)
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
          change definition73AllEdgeLiteralPrintedResidual
            (terminalPresentations free freePresentations terminal) epsilon
            (terminalState (.cut selection free fixed) d originalFixed input (Sum.inl terminal)) atom = _
          rw [terminalState_inl]
          have recursive := ihFree freePresentations epsilon freeFixed chart.1 freeZero terminal atom
          have localRead := (generalCutOutput_literalPrintedResidual data wf selection true whole
            epsilon wholeState (terminalAtomSigmaEquiv free ⟨terminal, atom⟩)).trans
            (generalCutOriginal_literalPrintedResidual wf.linePathWellFormed wf.parentAcyclic
              selection presentations epsilon state diagonal
              (generalCutOutputAtomEquiv data wf selection true
                (terminalAtomSigmaEquiv free ⟨terminal, atom⟩)).val)
          rw [readFree] at localRead
          exact recursive.trans localRead
      | inr terminal =>
          change definition73AllEdgeLiteralPrintedResidual
            (terminalPresentations fixed fixedPresentations terminal) epsilon
            (terminalState (.cut selection free fixed) d originalFixed input (Sum.inr terminal)) atom = _
          rw [terminalState_inr]
          have recursive := ihFixed fixedPresentations epsilon fixedFixed chart.2 fixedZero terminal atom
          have localRead := (generalCutOutput_literalPrintedResidual data wf selection false whole
            epsilon wholeState (terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩)).trans
            (generalCutOriginal_literalPrintedResidual wf.linePathWellFormed wf.parentAcyclic
              selection presentations epsilon state diagonal
              (generalCutOutputAtomEquiv data wf selection false
                (terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩)).val)
          rw [readFixed] at localRead
          exact recursive.trans localRead

/-- The same literal Bool branch, not a sum of a compressed original chain. -/
theorem terminal_branchResidual_eq_original
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (consumed : ∀ coordinate ∈ treeConsumedMask tree presentations,
      branchPrintedResidual presentations epsilon
        (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) coordinate = 0)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
    (branch : Bool) :
    branchPrintedResidual (terminalPresentations tree presentations terminal) epsilon
        (terminalState tree d fixed input terminal) (atom, branch) =
      branchPrintedResidual presentations epsilon
        (definition73GlueFixedPhase d data.incidence fixed input.1, input.2)
        (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, branch) := by
  have row := terminal_literalPrintedResidual_eq_original tree d presentations epsilon
    fixed input consumed terminal atom
  cases branch
  · exact congrArg (fun residual => residual.1.1) row
  · exact congrArg (fun residual => residual.1.2) row

/-- At every actual native root input, the terminal branch is an actual
consumed zero or exactly one retained original row. All supplied parameters
are unchanged; no source, contact or alignment premise is supplied. -/
theorem root_terminal_branchResidual_consumed_or_retained
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (roots : RootBlocks tree d) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (epsilon : ℝ) (times : data.incidence.Atom → ℝ)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
    (branch : Bool) :
    let coordinate := (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, branch)
    let original := (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
    let native := terminalState tree d fixed (starReader tree d (rootBlockReader tree d roots), times) terminal
    (coordinate ∈ treeConsumedMask tree presentations ∧
      branchPrintedResidual (terminalPresentations tree presentations terminal) epsilon native (atom, branch) = 0) ∨
    (coordinate ∉ treeConsumedMask tree presentations ∧
      branchPrintedResidual (terminalPresentations tree presentations terminal) epsilon native (atom, branch) =
        branchPrintedResidual presentations epsilon original coordinate) := by
  dsimp only
  have zero := rootBlockReader_consumedEquations tree d presentations roots fixed epsilon times
  have row := terminal_branchResidual_eq_original tree d presentations epsilon fixed
    (starReader tree d (rootBlockReader tree d roots), times) zero terminal atom branch
  by_cases member : (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, branch) ∈ treeConsumedMask tree presentations
  · exact Or.inl ⟨member, row.trans (zero _ member)⟩
  · exact Or.inr ⟨member, row⟩

/-- The OWN original chain source supplies the same row dichotomy on one
AE set simultaneously for every original fixed tuple, real epsilon, signed
clock, actual terminal, atom and Bool. No ambient-AE restriction is used. -/
theorem ae_blockMeasure_terminal_branchResidual_consumed_or_retained
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ block ∂blockMeasure tree d,
      ∀ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∀ epsilon : ℝ, ∀ times : data.incidence.Atom → ℝ,
          ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
            (branch : Bool),
      let coordinate := (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, branch)
      let original := (allEdgeReader tree d fixed block, times)
      let native := terminalState tree d fixed (starReader tree d block, times) terminal
      (coordinate ∈ treeConsumedMask tree presentations ∧
        branchPrintedResidual (terminalPresentations tree presentations terminal) epsilon native (atom, branch) = 0) ∨
      (coordinate ∉ treeConsumedMask tree presentations ∧
        branchPrintedResidual (terminalPresentations tree presentations terminal) epsilon native (atom, branch) =
          branchPrintedResidual presentations epsilon original coordinate) := by
  filter_upwards [ae_blockMeasure_consumedEquations tree d presentations] with block consumed
  intro fixed epsilon times terminal atom branch
  dsimp only
  have zero := consumed fixed epsilon times
  have row := terminal_branchResidual_eq_original tree d presentations epsilon fixed
    (starReader tree d block, times) zero terminal atom branch
  by_cases member : (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, branch) ∈ treeConsumedMask tree presentations
  · exact Or.inl ⟨member, row.trans (zero _ member)⟩
  · exact Or.inr ⟨member, row⟩

end

end Boltzmann.Molecule.ActualTerminalOriginalResidualRow
