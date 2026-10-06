module

public import Boltzmann.Molecule.Section14UniqueThreeGoodCount

/-!
# The same complete one-three DOWN execution has a good recorded tally

Serialize the supplied counted run with its exact pair count. Zero Four
and a positive pair count locate its first pair. Its two earlier free
references give a good piece on each regular-contact near/far subcase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- Keep the supplied complete execution and produce its literal tally,
forbidden-shape exclusions and two-case good count. -/
theorem section14_one_three_recorded_good (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (noBottom : M.NoCBottomFixedEnd) (joining : M.Atom)
    (three : M.degreeIn Finset.univ joining = 3)
    (others : ∀ a : M.Atom, a ≠ joining → M.degreeIn Finset.univ a = 4)
    {fin : DownState M} {t pair : ℕ}
    (run : M.DownCountedRun M.initialDownState fin t 0 pair)
    (finished : fin.remaining = ∅) (positive : 1 ≤ pair)
    {d : ℕ} (epsilon : ℝ) (presentations : M.Definition73AtomBranchPresentationFamily) :
    let support : Set (Definition94Variables d M) :=
      {state | ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon}
    ∃ (T : M.proposition1217Tally) (first second : M.Edge),
      T.start = Finset.univ ∧ M.proposition133DownRecordedRun M.initialDownState T.steps fin ∧
      T.fourCount = 0 ∧ (T.steps.countP fun entry => decide (M.PieceIsThirtyThreeA entry.1 entry.2)) = pair ∧
      (∀ entry ∈ T.steps, ¬ M.PieceIsThirtyThreeB entry.1 entry.2 ∧
        ¬ M.PieceIsFour entry.1 entry.2 ∧ ¬ M.PieceIsFortyFour entry.1 entry.2) ∧
      ∀ (links : InitialLinkData M) (layers : LayerData M) (index : Fin 2),
        let ctx : GoodnessContext d M := ⟨epsilon,
          support ∩ nearFarCases d M epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (M.section14RecordedPieces T.steps) := by
  intro support
  have invariant : M.DownInvariant M.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have mono := M.monoDownProperty_initialDownState noBottom
  obtain ⟨R, start, finish, recorded, four, pairCount, excluded⟩ :=
    M.p133_downCountedRun_elementary_replay path acyclic regular noTwo top bottom run invariant mono
  have noFour : ∀ entry ∈ R.steps, ¬ M.PieceIsFour entry.1 entry.2 := by
    intro entry member shape
    exact List.countP_eq_zero.mp four entry member (decide_eq_true shape)
  have lower : M.AllDegreeAtLeastThree M.initialDownState.remaining := by
    intro a _
    change 3 ≤ M.degreeIn Finset.univ a
    by_cases equal : a = joining
    · rw [equal, three]
    · rw [others a equal]; omega
  have existsPair : ∃ entry ∈ R.steps, M.PieceIsThirtyThreeA entry.1 entry.2 := by
    have count : 0 < (R.steps.countP fun entry => decide (M.PieceIsThirtyThreeA entry.1 entry.2)) := by omega
    obtain ⟨entry, member, shape⟩ := List.countP_pos_iff.mp count
    exact ⟨entry, member, of_decide_eq_true shape⟩
  obtain ⟨pre, current, next, A, post, steps, priorRun, _, _, shape, threes⟩ :=
    M.section14_down_first_pair path acyclic regular top bottom noTwo recorded invariant mono lower noFour existsPair
  obtain ⟨first, second, good⟩ := M.section14_one_three_first_pair_good_count path acyclic regular top bottom noTwo
    joining others R start steps priorRun threes shape (d := d) epsilon presentations
  let T : M.proposition1217Tally := ⟨R, finish.trans finished⟩
  exact ⟨T, first, second, start, recorded, four, pairCount,
    fun entry member => ⟨(excluded entry member).1, noFour entry member, (excluded entry member).2⟩, good⟩

end
end Boltzmann.Molecule.RawIncidence
