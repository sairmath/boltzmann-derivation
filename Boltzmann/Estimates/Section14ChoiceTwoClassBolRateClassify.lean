module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateTallyOrder

/-!
# Every terminal of a tally spine is a `{3}` or a `{2}` leaf (node B5)

Locked arXiv:2408.07818v3, Section 14.3 Point 5 and Definition 8.11.

Given the leaf certificates of a tally spine (`TallyLeafStatement`), every
terminal is a `ThreeLeaf` or a `TwoLeaf` (`tally_terminal_leaf`), never both
(`threeLeaf_not_twoLeaf`), and the terminals have one atom each
(`tally_terminal_one`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open Section14FixedTopCutStepLaw

noncomputable section

/-- A `{3}` leaf is not a `{2}` leaf. -/
theorem threeLeaf_not_twoLeaf {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) (t : TerminalComponent tree) (three : ThreeLeaf spine t) (two : TwoLeaf spine t) :
    False := by
  obtain ⟨n, single, degree⟩ := three.1
  obtain ⟨m, single', twoAt⟩ := two.1
  have same : n = m := by
    have member : n ∈ ({m} : Finset _) := by rw [← single', single]; exact Finset.mem_singleton_self n
    exact Finset.mem_singleton.mp member
  subst same
  have two' := twoAt.1
  rw [degree] at two'
  exact absurd two' (by decide)

section Tally

variable {data : MoleculeData} (wf : data.WellFormed) (tally : data.incidence.proposition1217Tally)
  (start : tally.start = Finset.univ)
  (peel : ∀ entry ∈ tally.steps, data.incidence.Section14FixedTopPeelStep entry.1 entry.2)

/-- The terminals of a tally spine have one atom each (F2). -/
theorem tally_terminal_one (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    ∀ t : TerminalComponent (sidedSpine_of_tally tally start peel wf).1,
      (terminalData (sidedSpine_of_tally tally start peel wf).1 t).incidence.atomCount = 1 :=
  (Section14FixedTopSpineOrderProof.sidedSpineOrder (sidedSpine_of_tally tally start peel wf).2 noEmpty
    (baseSmall_sidedSpine_of_tally tally start peel wf)).1

/-- **Every terminal of a tally spine is a `{3}` or a `{2}` leaf.** -/
theorem tally_terminal_leaf (leaves : TallyLeafStatement)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedTop : MixedFixedRootCompositionTopFixed.FixedEndsAreTop data) (regular : data.incidence.IsRegular)
    (shapes : ∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2)
    (t : TerminalComponent (sidedSpine_of_tally tally start peel wf).1) :
    ThreeLeaf (sidedSpine_of_tally tally start peel wf).2 t ∨
      TwoLeaf (sidedSpine_of_tally tally start peel wf).2 t := by
  have one := tally_terminal_one wf tally start peel noEmpty
  let a := originalAtomEquiv (sidedSpine_of_tally tally start peel wf).1 one t
  have back : terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 a = t := by
    change terminalOfOriginalAtom _ (terminalAtomSigmaEquiv _ ⟨t, soleAtom _ one t⟩) = t
    exact terminalOfOriginalAtom_sigma _ t _
  have complete := (tallyAtoms_complete_spec tally start peel).2.1 a
  obtain ⟨entry, inSteps, inStep⟩ := List.mem_flatMap.mp complete
  have inPiece : a ∈ entry.2 := by
    have spec := (stepAtoms_spec data.incidence (peel entry inSteps)).2.1
    rw [← spec]
    exact List.mem_toFinset.mpr inStep
  have facts := leaves wf tally start peel noEmpty fixedTop regular shapes entry inSteps
  rw [← back]
  rcases shapes entry inSteps with two | three | pair
  · exact Or.inr (facts.2.1 two a inPiece)
  · exact Or.inl (facts.1 three a inPiece)
  · obtain ⟨first, second, listed, threeFirst, twoSecond⟩ := facts.2.2 pair
    rw [listed] at inStep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inStep
    rcases inStep with same | same
    · rw [same]; exact Or.inl threeFirst
    · rw [same]; exact Or.inr twoSecond

end Tally

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
