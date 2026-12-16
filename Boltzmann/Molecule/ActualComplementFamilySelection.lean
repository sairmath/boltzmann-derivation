module

public import Boltzmann.Molecule.SimultaneousTerminalPresentations
public import Boltzmann.Molecule.ActualComplementZeroRowDecoder

/-!
# One original presentation family and the actual complementary-row partition

Choose the genuine fixed-first presentation at each selected whole-{3}
nonowner-copy terminal using the actual zero-row decoder. Lift these native
choices simultaneously to ONE original family. The selected sigma carrier
consists of all atoms in the selected actual terminals; no original atom
outside those terminals is changed. Empty components remain in the ambient
terminal type throughout.

The complete original local decoder and its family are kept as constructed
existential witnesses, not new caller premises. The two STAR labels keep Bool true
under the common family: no Direct/Swapped identification is made. Finally
partition the selected terminal carrier by the ACTUAL treeConsumedMask of
that common family. The consumed complement is retained, not discarded or
assigned an extra independent residual coordinate.

All choices precede dimension, fixed parameters, full signed clocks and Q.
This is the finite input producer for C2043/C2044, not a new measure law,
decoder transport, contact-limit theorem, or assumption record.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementFamilySelection

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalLocalLaws ActualTerminalConsumedMask
open ActualTreeConsumedMasks
open ActualCutTreeRegularContact ActualTerminalClassStarSource
open ActualNonownerNativeCopyFactor ActualComplementZeroRowDecoder
open SimultaneousTerminalPresentations
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.OriginalChainBranchResidual

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))

local notation "I" => {terminal : TerminalComponent tree // terminal ∈ parts}

/-- Construct the common original family and genuine native slots BEFORE
any analytic input, then split the actual selected carrier into its
unconsumed and consumed complementary rows. The first subcarrier supplies
the `unmarked` input of the actual simultaneous residual source theorem;
the second stays explicit and contributes no added residual variable. -/
theorem exists_actual_complement_family_selection
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : ∀ i : I,
      (terminalData tree i.val).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : (i : I) → NonOwnerBondAt tree i.val) :
    ∃ (atom : (i : I) → (terminalData tree i.val).incidence.Atom)
      (p : (i : I) →
        (terminalData tree i.val).incidence.Definition73AtomBranchPresentation (atom i))
      (localFamily : I → data.incidence.Definition73AtomBranchPresentationFamily)
      (side : I → Side)
      (first second : (i : I) → Definition73StarEdge (terminalData tree i.val).incidence)
      (common : data.incidence.Definition73AtomBranchPresentationFamily)
      (unconsumed consumed : Finset (TerminalComponent tree)),
      (∀ i : I,
        (terminalData tree i.val).incidence.atomKind (atom i) = .O ∧
        Direct (terminalPresentations tree (localFamily i) i.val (atom i)) (p i) ∧
        (nativeFixed tree i.val (copy i)).val =
          (if side i = .bottom then (p i).bottomEdgeAtSlot 0 else (p i).topEdgeAtSlot 0) ∧
        (nativeStar tree i.val (copy i)).val =
          (if side i = .bottom then (p i).topEdgeAtSlot 0 else (p i).bottomEdgeAtSlot 0) ∧
        (first i).val = branchBottomEdge
          (terminalPresentations tree (localFamily i) i.val) (atom i, true) ∧
        (second i).val = branchTopEdge
          (terminalPresentations tree (localFamily i) i.val) (atom i, true) ∧
        first i ≠ nativeStar tree i.val (copy i) ∧
        second i ≠ nativeStar tree i.val (copy i) ∧
        ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) (epsilon : ℝ),
          let native := terminalState tree d fixed
            (starReader tree d (rootBlockReader tree d roots), times) i.val
          let row := branchPrintedResidual (localFamily i) epsilon
            (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true)
          row = ((p i).outgoingPhasePair native.1).2 -
              ((p i).incomingPhasePair native.1).2 ∧
          ((p i).incomingPhasePair native.1).1 = roots.2 (copy i).1.val ∧
          ((p i).outgoingPhasePair native.1).1 = roots.2 (copy i).1.val ∧
          (row = 0 ↔
            (p i).outgoingPhasePair native.1 = definition73SerialOutput .O epsilon
                (native.2 (atom i), (p i).incomingPhasePair native.1) ∧
            (p i).updateAllEdgePhaseTimeState native
                (definition73SerialOutput .O epsilon
                  (native.2 (atom i), (p i).incomingPhasePair native.1),
                  native.2 (atom i)) = native)) ∧
      (∀ i : I,
        Direct (terminalPresentations tree common i.val (atom i)) (p i) ∧
        (first i).val = branchBottomEdge
          (terminalPresentations tree common i.val) (atom i, true) ∧
        (second i).val = branchTopEdge
          (terminalPresentations tree common i.val) (atom i, true)) ∧
      unconsumed ⊆ parts ∧ consumed ⊆ parts ∧
      Disjoint unconsumed consumed ∧ unconsumed ∪ consumed = parts ∧
      (∀ i : I, i.val ∈ unconsumed ↔
        (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∉ treeConsumedMask tree common) ∧
      (∀ i : I, i.val ∈ consumed ↔
        (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∈ treeConsumedMask tree common) ∧
      (∀ originalAtom : data.incidence.Atom,
        ((terminalAtomSigmaEquiv tree).symm originalAtom).1 ∉ parts →
          common originalAtom = original originalAtom) := by
  classical
  have geometry (i : I) :=
    exists_actual_complement_zero_row_decoder tree i.val (shape i) (copy i) original
  choose atom p localFamily side first second kind localDirect fixedSlot starSlot
    localFirstSlot localSecondSlot firstDifferent secondDifferent decoder using geometry
  let selected : Finset (Σ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.Atom) :=
    Finset.univ.filter (fun located => located.1 ∈ parts)
  let prescribed (located : ↥selected) :
      (terminalData tree located.val.1).incidence.Definition73AtomBranchPresentation located.val.2 :=
    terminalPresentations tree
      (localFamily ⟨located.val.1, (Finset.mem_filter.mp located.property).2⟩)
      located.val.1 located.val.2
  obtain ⟨common, commonSelected, commonOutside⟩ :=
    exists_simultaneous_terminal_presentations tree original selected prescribed
  have commonLocal (i : I) :
      Direct (terminalPresentations tree common i.val (atom i))
        (terminalPresentations tree (localFamily i) i.val (atom i)) := by
    have member : (⟨i.val, atom i⟩ : Σ terminal : TerminalComponent tree,
        (terminalData tree terminal).incidence.Atom) ∈ selected := by
      simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and, i.property]
    exact commonSelected ⟨⟨i.val, atom i⟩, member⟩
  have commonDirect (i : I) :
      Direct (terminalPresentations tree common i.val (atom i)) (p i) :=
    ⟨(commonLocal i).1.trans (localDirect i).1,
      (commonLocal i).2.1.trans (localDirect i).2.1,
      (commonLocal i).2.2.1.trans (localDirect i).2.2.1,
      (commonLocal i).2.2.2.trans (localDirect i).2.2.2⟩
  have firstSlot (i : I) : (first i).val =
      branchBottomEdge (terminalPresentations tree common i.val) (atom i, true) := by
    rw [localFirstSlot i]
    change (terminalData tree i.val).incidence.portEdge
        (terminalPresentations tree (localFamily i) i.val (atom i)).bottomSecond =
      (terminalData tree i.val).incidence.portEdge
        (terminalPresentations tree common i.val (atom i)).bottomSecond
    exact congrArg (terminalData tree i.val).incidence.portEdge (commonLocal i).2.1.symm
  have secondSlot (i : I) : (second i).val =
      branchTopEdge (terminalPresentations tree common i.val) (atom i, true) := by
    rw [localSecondSlot i]
    change (terminalData tree i.val).incidence.portEdge
        (terminalPresentations tree (localFamily i) i.val (atom i)).topSecond =
      (terminalData tree i.val).incidence.portEdge
        (terminalPresentations tree common i.val (atom i)).topSecond
    exact congrArg (terminalData tree i.val).incidence.portEdge (commonLocal i).2.2.2.symm
  let row (i : I) := (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true)
  let unconsumed := parts.filter (fun terminal =>
    ∃ member : terminal ∈ parts, row ⟨terminal, member⟩ ∉ treeConsumedMask tree common)
  let consumed := parts \ unconsumed
  have unconsumedSubset : unconsumed ⊆ parts := Finset.filter_subset _ _
  have consumedSubset : consumed ⊆ parts := Finset.sdiff_subset
  have unconsumedIff (i : I) : i.val ∈ unconsumed ↔
      row i ∉ treeConsumedMask tree common := by
    constructor
    · intro member
      obtain ⟨witness, unmarked⟩ := (Finset.mem_filter.mp member).2
      exact unmarked
    · intro unmarked
      exact Finset.mem_filter.mpr ⟨i.property, ⟨i.property, unmarked⟩⟩
  have consumedIff (i : I) : i.val ∈ consumed ↔
      row i ∈ treeConsumedMask tree common := by
    change i.val ∈ parts \ unconsumed ↔ _
    rw [Finset.mem_sdiff, unconsumedIff i]
    simp only [i.property, true_and, not_not]
  refine ⟨atom, p, localFamily, side, first, second, common, unconsumed, consumed,
    (fun i => ⟨kind i, localDirect i, fixedSlot i, starSlot i,
      localFirstSlot i, localSecondSlot i, firstDifferent i, secondDifferent i, decoder i⟩),
    (fun i => ⟨commonDirect i, firstSlot i, secondSlot i⟩),
    unconsumedSubset, consumedSubset, ?_, ?_, unconsumedIff, consumedIff, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro terminal unmarked marked
    exact (Finset.mem_sdiff.mp marked).2 unmarked
  · apply Finset.Subset.antisymm
    · intro terminal member
      rcases Finset.mem_union.mp member with unmarked | marked
      · exact unconsumedSubset unmarked
      · exact consumedSubset marked
    · intro terminal member
      by_cases unmarked : terminal ∈ unconsumed
      · exact Finset.mem_union.mpr (Or.inl unmarked)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨member, unmarked⟩))
  · intro originalAtom outside
    apply commonOutside originalAtom
    simpa only [selected, Finset.mem_filter, Finset.mem_univ, true_and] using outside

end

end Boltzmann.Molecule.ActualComplementFamilySelection
