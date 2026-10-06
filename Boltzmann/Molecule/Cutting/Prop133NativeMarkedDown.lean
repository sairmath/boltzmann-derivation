module

public import Boltzmann.Molecule.Cutting.Prop133DownCountedReplay

/-!
# Original DOWN on a marked native component

Construct a complete counted DOWN execution and its literal elementary
tally once. A source degree-three atom excludes every Four output; two
source marks force a pair by Proposition 12.2(3). The exact same replay
then has a positive 33A count and no 33B or 44 outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original DOWN on one connected native component with a source mark.
The same chronological tally has zero Four, and two source marks force
at least one 33A output. Both counts are derived from the actual run. -/
theorem p133_native_marked_down_tally
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (connected : M.IsOvConnected Finset.univ) (noBottom : M.NoCBottomFixedEnd)
    (degrees : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨ M.degreeIn Finset.univ a = 4)
    (marked : (M.degreeThreeAtoms Finset.univ).Nonempty) :
    ∃ (fin : DownState M) (t p : ℕ) (T : M.proposition1217Tally),
      M.DownCountedRun M.initialDownState fin t 0 p ∧ fin.remaining = ∅ ∧
      T.start = Finset.univ ∧ M.proposition133DownRecordedRun M.initialDownState T.steps fin ∧
      T.fourCount = 0 ∧
      (T.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) = p ∧
      (2 ≤ (M.degreeThreeAtoms Finset.univ).card → 1 ≤ p) ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  classical
  have invariant : M.DownInvariant M.initialDownState :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  have mono := M.monoDownProperty_initialDownState noBottom
  obtain ⟨fin, t, f, p, run, empty⟩ :=
    M.downExists_countedRun path acyclic regular top bottom M.initialDownState invariant mono
  obtain ⟨a, aMarked⟩ := marked
  have degree : M.degreeIn Finset.univ a = 3 := (Finset.mem_filter.mp aMarked).2
  have zero : f = 0 := by
    by_contra positive
    have full := M.downIsFull_of_countFour_pos path acyclic regular top bottom connected run
      invariant mono (Nat.pos_of_ne_zero positive)
    have four := (M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full a
    rw [M.degreeIn_univ_eq_degree path acyclic a, four] at degree
    omega
  have pairPositive (two : 2 ≤ (M.degreeThreeAtoms Finset.univ).card) : 1 ≤ p :=
    M.downProposition1223_first path acyclic regular top bottom noTwo connected noBottom
      ⟨a, Finset.mem_univ _⟩ run empty degrees (Or.inr two)
  obtain ⟨R, start, finish, recorded, four, pairs, excluded⟩ :=
    p133_downCountedRun_elementary_replay path acyclic regular noTwo top bottom run invariant mono
  let T : M.proposition1217Tally := { toproposition1217Run := R, complete := finish.trans empty }
  refine ⟨fin, t, p, T, zero ▸ run, empty, start, recorded, four.trans zero, pairs, pairPositive, ?_, ?_⟩
  · change R.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).1
  · change R.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).2

end Boltzmann.Molecule.RawIncidence
