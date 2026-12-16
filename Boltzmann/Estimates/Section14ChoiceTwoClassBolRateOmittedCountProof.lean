module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateParallel
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKindsProof

/-!
# The omitted clocks of a gain branch (node B5, item 3)

Locked arXiv:2408.07818v3, Section 14.3 Point 5 and (14.28), Proposition 9.8
((9.84)--(9.85): the clocks of the non-`{3}` pieces are not paid by the
projected clock domain), the count (9.54).

`tallyOmittedCount : TallyOmittedCountStatement`. In a branch of the reverse
integration of the tally spine of a gain package, the clocks omitted from the
projected domain are those of the terminals outside `genericThree spine g`:
the terminals that are not `{3}` leaves, and the gain terminals `g i`.

* The terminals of the tally spine are its one-atom leaves; every terminal is
  the terminal of one original atom (`terminalOfOriginalAtom_sigma`).
* Every original atom lies in the piece of a recorded step
  (`tallyAtoms_complete_spec`, `stepAtoms_spec`), and the atom of a `{3}` step
  is a `ThreeLeaf` (`tallyLeaf`). So a terminal that is not a `ThreeLeaf` is the
  terminal of an atom of a non-`{3}` piece.
* The atoms of the non-`{3}` pieces number at most their summed sizes, which is
  `nonThreeAtoms pkg` (`card_atoms_nonThree_le`); the gain terminals number at
  most `|I|`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open Section14FixedTopCutStepLaw RawIncidence MixedFixedRootCompositionTopFixed

noncomputable section

/-- **The atoms of the non-`{3}` pieces.** The atoms lying in a non-`{3}` piece
of a list of steps number at most the summed sizes of those pieces. -/
theorem card_atoms_nonThree_le {M : RawIncidence} (steps : List (Finset M.Atom × Finset M.Atom)) :
    (Finset.univ.filter fun a => ∃ entry ∈ steps, ¬ M.PieceIsThree entry.1 entry.2 ∧ a ∈ entry.2).card ≤
      ((steps.filter fun entry => !decide (M.PieceIsThree entry.1 entry.2)).map
        fun entry => entry.2.card).sum := by
  induction steps with
  | nil => simp
  | cons sa rest ih =>
      have split : (Finset.univ.filter fun a =>
            ∃ entry ∈ sa :: rest, ¬ M.PieceIsThree entry.1 entry.2 ∧ a ∈ entry.2) ⊆
          (if M.PieceIsThree sa.1 sa.2 then ∅ else sa.2) ∪
            (Finset.univ.filter fun a => ∃ entry ∈ rest, ¬ M.PieceIsThree entry.1 entry.2 ∧ a ∈ entry.2) := by
        intro a member
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at member
        obtain ⟨entry, inList, notThree, inPiece⟩ := member
        rcases inList with same | inRest
        · subst same
          apply Finset.mem_union_left
          rw [ite_eq_right notThree]
          exact inPiece
        · apply Finset.mem_union_right
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨entry, inRest, notThree, inPiece⟩
      have head : (if M.PieceIsThree sa.1 sa.2 then ∅ else sa.2).card +
            ((rest.filter fun entry => !decide (M.PieceIsThree entry.1 entry.2)).map
              fun entry => entry.2.card).sum =
          (((sa :: rest).filter fun entry => !decide (M.PieceIsThree entry.1 entry.2)).map
            fun entry => entry.2.card).sum := by
        by_cases three : M.PieceIsThree sa.1 sa.2
        · rw [ite_eq_left three, List.filter_cons_of_neg (by simp [three])]
          simp
        · rw [ite_eq_right three, List.filter_cons_of_pos (by simp [three])]
          simp
      calc
        _ ≤ _ := Finset.card_le_card split
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_left ih _
        _ = _ := head

/-- **The omitted clocks of a branch** (`TallyOmittedCountStatement`): the
terminals outside `genericThree spine g` number at most
`nonThreeAtoms pkg + |I|`. -/
theorem tallyOmittedCount : TallyOmittedCountStatement := by
  intro data wf noEmpty fixedTop regular d epsilon support I _ pkg g
  let spine := sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf
  have one := tally_terminal_one wf pkg.tally pkg.start pkg.peel noEmpty
  let nonThreePieceAtoms : Finset data.incidence.Atom := Finset.univ.filter fun a =>
    ∃ entry ∈ pkg.tally.steps, ¬ data.incidence.PieceIsThree entry.1 entry.2 ∧ a ∈ entry.2
  have notThreeLeaves : (Finset.univ.filter fun t => ¬ ThreeLeaf spine.2 t) ⊆
      nonThreePieceAtoms.image (terminalOfOriginalAtom spine.1) := by
    intro t member
    have notThreeLeaf : ¬ ThreeLeaf spine.2 t := (Finset.mem_filter.mp member).2
    let a := terminalAtomSigmaEquiv spine.1 ⟨t, soleAtom spine.1 one t⟩
    have back : terminalOfOriginalAtom spine.1 a = t := terminalOfOriginalAtom_sigma spine.1 t _
    have complete := (tallyAtoms_complete_spec pkg.tally pkg.start pkg.peel).2.1 a
    obtain ⟨entry, inSteps, inStep⟩ := List.mem_flatMap.mp complete
    have inPiece : a ∈ entry.2 := by
      have spec := (stepAtoms_spec data.incidence (pkg.peel entry inSteps)).2.1
      rw [← spec]
      exact List.mem_toFinset.mpr inStep
    have notThree : ¬ data.incidence.PieceIsThree entry.1 entry.2 := by
      intro three
      have leaf := (Section14ChoiceTwoClassBolRateLeafKindsProof.tallyLeaf wf pkg.tally pkg.start pkg.peel
        noEmpty fixedTop regular pkg.shapes entry inSteps).1 three a inPiece
      rw [back] at leaf
      exact notThreeLeaf leaf
    exact Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, entry, inSteps, notThree, inPiece⟩, back⟩
  have omitted : Finset.univ \ genericThree spine.2 g ⊆
      (Finset.univ.filter fun t => ¬ ThreeLeaf spine.2 t) ∪ Finset.univ.image g := by
    intro t member
    have outside : t ∉ genericThree spine.2 g := (Finset.mem_sdiff.mp member).2
    by_cases three : ThreeLeaf spine.2 t
    · apply Finset.mem_union_right
      by_contra notImage
      exact outside (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, three⟩, notImage⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, three⟩)
  have atoms : nonThreePieceAtoms.card ≤ nonThreeAtoms pkg := card_atoms_nonThree_le pkg.tally.steps
  have gains : (Finset.univ.image g).card ≤ Fintype.card I := by
    simpa only [Finset.card_univ] using Finset.card_image_le (s := (Finset.univ : Finset I)) (f := g)
  calc
    (Finset.univ \ genericThree spine.2 g).card ≤
        ((Finset.univ.filter fun t => ¬ ThreeLeaf spine.2 t) ∪ Finset.univ.image g).card :=
      Finset.card_le_card omitted
    _ ≤ (Finset.univ.filter fun t => ¬ ThreeLeaf spine.2 t).card + (Finset.univ.image g).card :=
      Finset.card_union_le _ _
    _ ≤ (nonThreePieceAtoms.image (terminalOfOriginalAtom spine.1)).card + Fintype.card I :=
      Nat.add_le_add (Finset.card_le_card notThreeLeaves) gains
    _ ≤ nonThreePieceAtoms.card + Fintype.card I := Nat.add_le_add_right Finset.card_image_le _
    _ ≤ nonThreeAtoms pkg + Fintype.card I := Nat.add_le_add_right atoms _

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
