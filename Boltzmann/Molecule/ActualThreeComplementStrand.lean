module

public import Boltzmann.Molecule.ActualThreeNativePairing
public import Boltzmann.Molecule.ActualTerminalConsumedMask

/-!
# The joint original source of an actual `{3}` complementary strand

For the two actual STAR ends of an O-serial strand different from the
specified nonowner copied strand, classify their original source JOINTLY.
If both are split-class bonds, their native O incidence reflects to one
original maximal class, so they read ONE root owned at THIS terminal.
Mixed root/untouched cases force the untouched original end to be nonbond.
The remaining case retains both untouched coordinates without identifying
them, even when their original maximal class is the same.

The original Bool vector rows incident to any untouched coordinate are
proved absent from the actual recursive consumed mask. This includes
untouched bonds of nonsplit classes. These are literal original rows, not
an assertion that a compressed terminal serial pair is an adjacent original
row. Their subsequent integration and the radial contact pairing remain.

All phase identities are pointwise for the SAME grouped ancestor source,
the SAME original fixed tuple and C2010's actual copy-coordinate override.
There is no substitution of a signed-clock volume by radial contact law.
Ignored draft: ROOT alone compiles and promotes it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThreeComplementStrand

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalStarOrigin
open ActualTerminalAtomPartition ActualTerminalOwnedChain ActualTerminalClassStarSource
open ActualTerminalRootGrouping ActualTerminalStarBlocks ActualNonownerNativeCopyFactor
open ActualOriginalSourceNativeCopies ActualThreeNativePairing
open ActualTerminalClassReflection ActualTerminalOriginalForms
open ActualTreeConsumedMasks ActualTerminalConsumedMask ActualNestedConsumedMask
open RawIncidence.OvSegment AffectedSegmentPorts OriginalChainBranchResidual

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

private theorem class_eq_of_same {M : RawIncidence} {first second : M.Edge}
    (same : M.SameMaximalOvSegment first second) :
    M.maximalOvSegmentOf first = M.maximalOvSegmentOf second := by
  apply Subtype.ext
  exact (M.maximalOvSegmentEdges_eq_iff _ _).mpr same

/-- A literal original row adjacent to an untouched source coordinate is
still a retained vector row. No terminal/original adjacency is presumed. -/
theorem untouched_rows_not_consumed
    (untouched : UntouchedStar tree)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (coordinate : data.incidence.Atom × Bool)
    (incident : branchBottomEdge presentations coordinate = untouched.val.val ∨
      branchTopEdge presentations coordinate = untouched.val.val) :
    coordinate ∉ treeConsumedMask tree presentations := by
  intro member
  obtain ⟨kind, bottomBond, topBond, split⟩ :=
    (mem_treeConsumedMask_iff_split tree presentations coordinate).mp member
  apply untouched.property
  rcases incident with bottom | top
  · rw [← bottom]
    exact ⟨bottomBond, split⟩
  · rw [← top]
    refine ⟨topBond, ?_⟩
    have same := class_eq_of_same
      (data.incidence.sameMaximalOvSegment_of_oSerialNext
        ⟨coordinate.1, kind, branch_serial presentations coordinate⟩)
    rw [← same]
    exact split

private theorem bond_class
    (c : data.incidence.MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c)) :
    data.incidence.maximalOvSegmentOf bond.val.val = c := by
  have member : bond.val.val ∈ c.val := by
    rw [← canonicalOriginalSegment_edges wf.linePathWellFormed c]
    exact List.mem_toFinset.mpr
      ((mem_bondsInSegment (canonicalOriginalSegment wf.linePathWellFormed c)
        bond.val).mp bond.property)
  exact (data.incidence.existsUnique_maximalOvSegment bond.val.val).unique
    (data.incidence.mem_maximalOvSegmentOf bond.val.val) member

private theorem mixed_untouched_not_bond
    (c : OriginalSplitClass tree)
    (untouched : UntouchedStar tree)
    (sameClass : data.incidence.maximalOvSegmentOf untouched.val.val = c.val) :
    data.incidence.edgeForm untouched.val.val ≠ .bond := by
  intro isBond
  apply untouched.property
  refine ⟨isBond, ?_⟩
  rw [sameClass]
  exact c.property

variable (terminal : TerminalComponent tree)

/-- Joint source classification of the complementary O strand of the SAME
actual whole-{3} terminal. Both split bonds share a single owned root;
otherwise the exact untouched coordinates are retained. The mixed cases
also expose their original nonbond end, so no endpoint is silently put into
a copied bond factor. `untouched_rows_not_consumed` applies to every returned
untouched coordinate and its actual original incident rows. -/
theorem complementary_pair_original_source
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (first second : Definition73StarEdge (terminalData tree terminal).incidence)
    (atom : (terminalData tree terminal).incidence.Atom)
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (serial : (terminalData tree terminal).incidence.SerialPairAt atom first.val second.val)
    (firstDifferent : first ≠ nativeStar tree terminal copy)
    (secondDifferent : second ≠ nativeStar tree terminal copy) :
    let originalFirst := terminalStarSigmaEquiv tree ⟨terminal, first⟩
    let originalSecond := terminalStarSigmaEquiv tree ⟨terminal, second⟩
    let read := fun (d : ℕ)
      (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (grouped : GroupedRootBlocks tree d)
      (copies : NonOwnerBondAt tree terminal → PhasePoint d) =>
        (allEdgeReader tree d fixed
          (overrideBlocks tree terminal d (groupedBlockReader tree d grouped) copies)
          originalFirst.val,
         allEdgeReader tree d fixed
          (overrideBlocks tree terminal d (groupedBlockReader tree d grouped) copies)
          originalSecond.val)
    (∃ (c : OwnedClass tree terminal)
        (firstBond secondBond : BondAt tree terminal c.val),
      terminalStarBlocksEquiv tree terminal (Sum.inr ⟨c.val, firstBond⟩) = first ∧
      terminalStarBlocksEquiv tree terminal (Sum.inr ⟨c.val, secondBond⟩) = second ∧
      originalFirst = starBlockEquiv tree (Sum.inr ⟨c.val, firstBond.val⟩) ∧
      originalSecond = starBlockEquiv tree (Sum.inr ⟨c.val, secondBond.val⟩) ∧
      ∀ d fixed grouped copies,
        read d fixed grouped copies = (grouped.2 terminal c, grouped.2 terminal c)) ∨
    (∃ (left right : UntouchedOwned tree terminal),
      terminalStarBlocksEquiv tree terminal (Sum.inl left) = first ∧
      terminalStarBlocksEquiv tree terminal (Sum.inl right) = second ∧
      originalFirst = left.val.val ∧ originalSecond = right.val.val ∧
      ∀ d fixed grouped copies,
        read d fixed grouped copies = (grouped.1 terminal left, grouped.1 terminal right)) ∨
    (∃ (c : OwnedClass tree terminal) (bond : BondAt tree terminal c.val)
        (untouched : UntouchedOwned tree terminal),
      terminalStarBlocksEquiv tree terminal (Sum.inr ⟨c.val, bond⟩) = first ∧
      terminalStarBlocksEquiv tree terminal (Sum.inl untouched) = second ∧
      originalFirst = starBlockEquiv tree (Sum.inr ⟨c.val, bond.val⟩) ∧
      originalSecond = untouched.val.val ∧
      data.incidence.edgeForm originalSecond.val ≠ .bond ∧
      ∀ d fixed grouped copies,
        read d fixed grouped copies = (grouped.2 terminal c, grouped.1 terminal untouched)) ∨
    (∃ (untouched : UntouchedOwned tree terminal)
        (c : OwnedClass tree terminal) (bond : BondAt tree terminal c.val),
      terminalStarBlocksEquiv tree terminal (Sum.inl untouched) = first ∧
      terminalStarBlocksEquiv tree terminal (Sum.inr ⟨c.val, bond⟩) = second ∧
      originalFirst = untouched.val.val ∧
      originalSecond = starBlockEquiv tree (Sum.inr ⟨c.val, bond.val⟩) ∧
      data.incidence.edgeForm originalFirst.val ≠ .bond ∧
      ∀ d fixed grouped copies,
        read d fixed grouped copies = (grouped.1 terminal untouched, grouped.2 terminal c)) := by
  dsimp only
  have nativeSame : (terminalData tree terminal).incidence.SameMaximalOvSegment
      first.val second.val := by
    rcases serial with forward | backward
    · exact (terminalData tree terminal).incidence.sameMaximalOvSegment_of_oSerialNext
        ⟨atom, kind, forward⟩
    · exact (terminalData tree terminal).incidence.sameMaximalOvSegment_symm
        ((terminalData tree terminal).incidence.sameMaximalOvSegment_of_oSerialNext
          ⟨atom, kind, backward⟩)
  have originalSame := terminalOriginalEdge_sameClass tree terminal
    first.val second.val nativeSame
  rw [terminalOriginalEdge_star, terminalOriginalEdge_star] at originalSame
  have originalClass := class_eq_of_same originalSame
  rcases remaining_star_original_source tree terminal shape copy first firstDifferent with
    ⟨left, leftRead, leftOriginal, leftPhase⟩ |
      ⟨leftClass, leftBond, leftRead, leftOriginal, leftPhase⟩
  · rcases remaining_star_original_source tree terminal shape copy second secondDifferent with
      ⟨right, rightRead, rightOriginal, rightPhase⟩ |
        ⟨rightClass, rightBond, rightRead, rightOriginal, rightPhase⟩
    · refine Or.inr (Or.inl ⟨left, right, leftRead, rightRead,
        leftOriginal, rightOriginal, ?_⟩)
      intro d fixed grouped copies
      exact Prod.ext (leftPhase d fixed grouped copies) (rightPhase d fixed grouped copies)
    · have classHere : data.incidence.maximalOvSegmentOf left.val.val.val =
          rightClass.val.val := by
        rw [leftOriginal, rightOriginal] at originalClass
        exact originalClass.trans (bond_class (wf := wf) rightClass.val.val rightBond.val)
      have nonbond := mixed_untouched_not_bond tree rightClass.val left.val classHere
      refine Or.inr (Or.inr (Or.inr ⟨left, rightClass, rightBond,
        leftRead, rightRead, leftOriginal, rightOriginal, ?_, ?_⟩))
      · rw [leftOriginal]
        exact nonbond
      · intro d fixed grouped copies
        exact Prod.ext (leftPhase d fixed grouped copies) (rightPhase d fixed grouped copies)
  · rcases remaining_star_original_source tree terminal shape copy second secondDifferent with
      ⟨right, rightRead, rightOriginal, rightPhase⟩ |
        ⟨rightClass, rightBond, rightRead, rightOriginal, rightPhase⟩
    · have classHere : data.incidence.maximalOvSegmentOf right.val.val.val =
          leftClass.val.val := by
        rw [leftOriginal, rightOriginal] at originalClass
        exact originalClass.symm.trans (bond_class (wf := wf) leftClass.val.val leftBond.val)
      have nonbond := mixed_untouched_not_bond tree leftClass.val right.val classHere
      refine Or.inr (Or.inr (Or.inl ⟨leftClass, leftBond, right,
        leftRead, rightRead, leftOriginal, rightOriginal, ?_, ?_⟩))
      · rw [rightOriginal]
        exact nonbond
      · intro d fixed grouped copies
        exact Prod.ext (leftPhase d fixed grouped copies) (rightPhase d fixed grouped copies)
    · have classEq : leftClass = rightClass := by
        apply Subtype.ext
        apply Subtype.ext
        rw [leftOriginal, rightOriginal] at originalClass
        exact (bond_class (wf := wf) leftClass.val.val leftBond.val).symm.trans
          (originalClass.trans (bond_class (wf := wf) rightClass.val.val rightBond.val))
      subst rightClass
      refine Or.inl ⟨leftClass, leftBond, rightBond, leftRead, rightRead,
        leftOriginal, rightOriginal, ?_⟩
      intro d fixed grouped copies
      exact Prod.ext (leftPhase d fixed grouped copies) (rightPhase d fixed grouped copies)

end

end Boltzmann.Molecule.ActualThreeComplementStrand
