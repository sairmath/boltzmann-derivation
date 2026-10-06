module

public import Boltzmann.Molecule.ActualTerminalUncutClass
public import Boltzmann.Molecule.ActualTerminalClassStarSource
public import Boltzmann.Molecule.ActualTerminalCutClass
public import Boltzmann.Molecule.ActualTreeConsumedMasks
public import Boltzmann.Molecule.ActualBothChildConsumedUnion

/-!
# Exact tree consumption on the genuine original split-class source

The existing two-sided cut-mask theorem identifies the recursively consumed
original coordinates with the masks of the actual terminal atom fibers.
Thus a consumed slot is exactly an original O branch with two bond ends in
an original terminal-split class. A split class need not have any internal
O slot: single-bond classes remain in the independently defined source.

That SAME original chain source supplies all consumed equations, both
pointwise at its native root reader and on one source-AE set simultaneously
for every original fixed tuple, real epsilon and signed clock tuple.
No ambient-AE statement is restricted to a singular contact measure.
No terminal-kernel composition or whole Proposition 8.18 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalConsumedMask

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalUncutClass ActualTerminalCutClass
open ActualTerminalClassFamily ActualTerminalClassStarSource
open ActualTreeConsumedMasks ActualMaskedBranchRemainder ActualNestedConsumedMask
open ActualBothChildClassAllocation ActualBothChildConsumedUnion
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors

noncomputable section

section Cut

variable {data : MoleculeData} {wf : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixed : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))

private theorem cut_root_member_terminal
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (coordinate : data.incidence.Atom × Bool)
    (member : coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations selection) :
    ∃ terminal : TerminalComponent (.cut selection free fixed),
      coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations
        (terminalAtomFiber (.cut selection free fixed) terminal) := by
  have facts := (mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic
    presentations selection coordinate).mp member
  have splitClass := originalClassAffected_split_cut selection free fixed _ facts.2.2.2
  obtain ⟨terminal, affected⟩ :=
    (originalClassSplit_iff_exists_affected (.cut selection free fixed) _).mp splitClass
  exact ⟨terminal,
    (mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic presentations
      (terminalAtomFiber (.cut selection free fixed) terminal) coordinate).mpr
      ⟨facts.1, facts.2.1, facts.2.2.1, affected⟩⟩

private theorem cut_mask_transport (side : Bool)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (chosen : Finset (generalCutOutputData data wf selection side).incidence.Atom) :
    actualConsumedMask wf.linePathWellFormed presentations selection ∪
      childMaskLift data wf selection side
        (actualConsumedMask
          (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
          (generalCutOutputBranchPresentationFamily data wf selection side
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic selection presentations)) chosen) =
      actualConsumedMask wf.linePathWellFormed presentations selection ∪
        actualConsumedMask wf.linePathWellFormed presentations
          (originalChildSelection data wf selection side chosen) :=
  actual_both_child_consumedMask_union data wf selection side presentations chosen

variable
  (ihFree : ∀ (p : (generalCutOutputData data wf selection true).incidence.Definition73AtomBranchPresentationFamily)
      coordinate,
    coordinate ∈ treeConsumedMask free p ↔ ∃ terminal : TerminalComponent free,
      coordinate ∈ actualConsumedMask
        (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed p
        (terminalAtomFiber free terminal))
  (ihFixed : ∀ (p : (generalCutOutputData data wf selection false).incidence.Definition73AtomBranchPresentationFamily)
      coordinate,
    coordinate ∈ treeConsumedMask fixed p ↔ ∃ terminal : TerminalComponent fixed,
      coordinate ∈ actualConsumedMask
        (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed p
        (terminalAtomFiber fixed terminal))

include ihFree ihFixed

private theorem cut_member_terminal
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (coordinate : data.incidence.Atom × Bool)
    (member : coordinate ∈ treeConsumedMask (.cut selection free fixed) presentations) :
    ∃ terminal : TerminalComponent (.cut selection free fixed),
      coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations
        (terminalAtomFiber (.cut selection free fixed) terminal) := by
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection presentations
  let freePresentations :=
    generalCutOutputBranchPresentationFamily data wf selection true whole
  let fixedPresentations :=
    generalCutOutputBranchPresentationFamily data wf selection false whole
  rcases Finset.mem_union.mp member with parentFree | fixedMember
  · rcases Finset.mem_union.mp parentFree with parent | freeMember
    · exact cut_root_member_terminal selection free fixed presentations coordinate parent
    · obtain ⟨child, childMember, same⟩ := Finset.mem_image.mp freeMember
      obtain ⟨terminal, terminalMember⟩ := (ihFree freePresentations child).mp childMember
      have transferred : coordinate ∈
          actualConsumedMask wf.linePathWellFormed presentations selection ∪
            childMaskLift data wf selection true
              (actualConsumedMask
                (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
                freePresentations (terminalAtomFiber free terminal)) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨child, terminalMember, same⟩)
      rw [cut_mask_transport selection true presentations
        (terminalAtomFiber free terminal)] at transferred
      rcases Finset.mem_union.mp transferred with parent | originalMember
      · exact cut_root_member_terminal selection free fixed presentations coordinate parent
      · refine ⟨Sum.inl terminal, ?_⟩
        rw [terminalAtomFiber_inl]
        exact originalMember
  · obtain ⟨child, childMember, same⟩ := Finset.mem_image.mp fixedMember
    obtain ⟨terminal, terminalMember⟩ := (ihFixed fixedPresentations child).mp childMember
    have transferred : coordinate ∈
        actualConsumedMask wf.linePathWellFormed presentations selection ∪
          childMaskLift data wf selection false
            (actualConsumedMask
              (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
              fixedPresentations (terminalAtomFiber fixed terminal)) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨child, terminalMember, same⟩)
    rw [cut_mask_transport selection false presentations
      (terminalAtomFiber fixed terminal)] at transferred
    rcases Finset.mem_union.mp transferred with parent | originalMember
    · exact cut_root_member_terminal selection free fixed presentations coordinate parent
    · refine ⟨Sum.inr terminal, ?_⟩
      rw [terminalAtomFiber_inr]
      exact originalMember

private theorem terminal_member_cut
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (coordinate : data.incidence.Atom × Bool)
    (terminal : TerminalComponent (.cut selection free fixed))
    (member : coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations
      (terminalAtomFiber (.cut selection free fixed) terminal)) :
    coordinate ∈ treeConsumedMask (.cut selection free fixed) presentations := by
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection presentations
  let freePresentations :=
    generalCutOutputBranchPresentationFamily data wf selection true whole
  let fixedPresentations :=
    generalCutOutputBranchPresentationFamily data wf selection false whole
  cases terminal with
  | inl terminal =>
      rw [terminalAtomFiber_inl] at member
      have lifted : coordinate ∈
          actualConsumedMask wf.linePathWellFormed presentations selection ∪
            childMaskLift data wf selection true
              (actualConsumedMask
                (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
                freePresentations (terminalAtomFiber free terminal)) := by
        rw [cut_mask_transport selection true presentations (terminalAtomFiber free terminal)]
        exact Finset.mem_union_right _ member
      rcases Finset.mem_union.mp lifted with parent | childMember
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ parent)
      · obtain ⟨child, originalMember, same⟩ := Finset.mem_image.mp childMember
        have recursive := (ihFree freePresentations child).mpr ⟨terminal, originalMember⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨child, recursive, same⟩))
  | inr terminal =>
      rw [terminalAtomFiber_inr] at member
      have lifted : coordinate ∈
          actualConsumedMask wf.linePathWellFormed presentations selection ∪
            childMaskLift data wf selection false
              (actualConsumedMask
                (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
                fixedPresentations (terminalAtomFiber fixed terminal)) := by
        rw [cut_mask_transport selection false presentations (terminalAtomFiber fixed terminal)]
        exact Finset.mem_union_right _ member
      rcases Finset.mem_union.mp lifted with parent | childMember
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ parent)
      · obtain ⟨child, originalMember, same⟩ := Finset.mem_image.mp childMember
        have recursive := (ihFixed fixedPresentations child).mpr ⟨terminal, originalMember⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨child, recursive, same⟩)

end Cut

/-- Every recursive consumed coordinate is detected by one literal original
terminal atom fiber, and conversely. Both child sides retain their own
ordered branch labels; complete atom-empty components are not removed. -/
theorem mem_treeConsumedMask_iff_terminal
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (coordinate : data.incidence.Atom × Bool),
      coordinate ∈ treeConsumedMask tree presentations ↔
        ∃ terminal : TerminalComponent tree,
          coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations
            (terminalAtomFiber tree terminal) := by
  induction tree with
  | leaf data wf =>
      intro presentations coordinate
      constructor
      · intro member
        exact False.elim (Finset.notMem_empty coordinate member)
      · rintro ⟨terminal, member⟩
        have facts := (mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic
          presentations (terminalAtomFiber (.leaf data wf) terminal) coordinate).mp member
        exact False.elim (not_originalClassSplit_leaf data wf _
          ((originalClassSplit_iff_exists_affected (.leaf data wf) _).mpr
            ⟨terminal, facts.2.2.2⟩))
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro presentations coordinate
      constructor
      · exact cut_member_terminal selection free fixed ihFree ihFixed presentations coordinate
      · rintro ⟨terminal, member⟩
        exact terminal_member_cut selection free fixed ihFree ihFixed
          presentations coordinate terminal member

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

/-- Exact original-coordinate characterization, not a bond-terminal test.
Single-bond split classes may have no coordinate satisfying the two-bond
neighbor condition and nevertheless remain in the original source. -/
theorem mem_treeConsumedMask_iff_split
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (coordinate : data.incidence.Atom × Bool) :
    coordinate ∈ treeConsumedMask tree presentations ↔
      data.incidence.atomKind coordinate.1 = .O ∧
      data.incidence.edgeForm (branchBottomEdge presentations coordinate) = .bond ∧
      data.incidence.edgeForm (branchTopEdge presentations coordinate) = .bond ∧
      OriginalClassSplit tree
        (data.incidence.maximalOvSegmentOf (branchBottomEdge presentations coordinate)) := by
  rw [mem_treeConsumedMask_iff_terminal]
  constructor
  · rintro ⟨terminal, member⟩
    have facts := (mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic
      presentations (terminalAtomFiber tree terminal) coordinate).mp member
    exact ⟨facts.1, facts.2.1, facts.2.2.1,
      (originalClassSplit_iff_exists_affected tree _).mpr ⟨terminal, facts.2.2.2⟩⟩
  · rintro ⟨kind, bottomBond, topBond, splitClass⟩
    obtain ⟨terminal, affected⟩ :=
      (originalClassSplit_iff_exists_affected tree _).mp splitClass
    exact ⟨terminal,
      (mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic
        presentations (terminalAtomFiber tree terminal) coordinate).mpr
        ⟨kind, bottomBond, topBond, affected⟩⟩

variable (d : ℕ)

private theorem consumedEquations_of_diagonal
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (block : PhaseBlocks tree d)
    (diagonal : ∀ edgeClass left right, block.2 edgeClass left = block.2 edgeClass right)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (epsilon : ℝ) (times : data.incidence.Atom → ℝ)
    (coordinate : data.incidence.Atom × Bool)
    (member : coordinate ∈ treeConsumedMask tree presentations) :
    branchPrintedResidual presentations epsilon
      (allEdgeReader tree d fixed block, times) coordinate = 0 := by
  obtain ⟨terminal, terminalMember⟩ :=
    (mem_treeConsumedMask_iff_terminal tree presentations coordinate).mp member
  have affectedDiagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed
      (terminalAtomFiber tree terminal) d (allEdgeReader tree d fixed block) := by
    intro edgeClass left right
    let splitClass : OriginalSplitClass tree :=
      ⟨edgeClass.val,
        (originalClassSplit_iff_exists_affected tree edgeClass.val).mpr
          ⟨terminal, edgeClass.property⟩⟩
    rw [allEdgeReader_bond tree d fixed block splitClass left,
      allEdgeReader_bond tree d fixed block splitClass right]
    exact diagonal splitClass left right
  exact (actualConsumedEquations_iff_originalAffectedBondDiagonal wf.linePathWellFormed
    presentations (terminalAtomFiber tree terminal) epsilon
    (allEdgeReader tree d fixed block, times)).mpr affectedDiagonal coordinate terminalMember

/-- Every native root block satisfies all actual tree-consumed equations
pointwise, with the SAME original fixed phases and every signed clock. -/
theorem rootBlockReader_consumedEquations
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (roots : RootBlocks tree d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (epsilon : ℝ) (times : data.incidence.Atom → ℝ) :
    ∀ coordinate ∈ treeConsumedMask tree presentations,
      branchPrintedResidual presentations epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times) coordinate = 0 := by
  intro coordinate member
  exact consumedEquations_of_diagonal tree d presentations (rootBlockReader tree d roots)
    (fun _ _ _ => rfl) fixed epsilon times coordinate member

/-- The independent original chain-family source, not an ambient or contact
measure, supplies ONE diagonal set for all of its genuine original bonds. -/
theorem ae_familyMeasure_diagonal :
    ∀ᵐ phases ∂familyMeasure tree d,
      ∀ edgeClass left right, phases edgeClass left = phases edgeClass right := by
  have measurableDiagonal : MeasurableSet
      {phases : ClassPhases tree d |
        ∀ edgeClass left right, phases edgeClass left = phases edgeClass right} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun edgeClass => MeasurableSet.iInter fun left =>
      MeasurableSet.iInter fun right => measurableSet_eq_fun
        ((measurable_pi_apply left).comp (measurable_pi_apply edgeClass))
        ((measurable_pi_apply right).comp (measurable_pi_apply edgeClass))
  rw [familyMeasure_eq_root_map]
  exact (ae_map_iff (measurable_rootPhases tree d).aemeasurable measurableDiagonal).mpr
    (Filter.Eventually.of_forall fun _ _ _ _ => rfl)

/-- One full-measure set for the OWN original whole STAR source supplies
every tree-consumed equation simultaneously for all original fixed tuples,
real diameters and signed clocks. No source-support premise is required. -/
theorem ae_blockMeasure_consumedEquations
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ block ∂blockMeasure tree d,
      ∀ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∀ epsilon : ℝ, ∀ times : data.incidence.Atom → ℝ,
          ∀ coordinate ∈ treeConsumedMask tree presentations,
            branchPrintedResidual presentations epsilon
              (allEdgeReader tree d fixed block, times) coordinate = 0 := by
  have simultaneous : ∀ᵐ block ∂blockMeasure tree d,
      ∀ edgeClass left right, block.2 edgeClass left = block.2 edgeClass right :=
    Measure.quasiMeasurePreserving_snd.ae (ae_familyMeasure_diagonal tree d)
  filter_upwards [simultaneous] with block diagonal
  intro fixed epsilon times coordinate member
  exact consumedEquations_of_diagonal tree d presentations block diagonal
    fixed epsilon times coordinate member

end

end Boltzmann.Molecule.ActualTerminalConsumedMask
