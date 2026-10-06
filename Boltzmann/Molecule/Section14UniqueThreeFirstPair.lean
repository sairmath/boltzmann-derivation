module

public import Boltzmann.Molecule.Section14DownFirstPair
public import Boltzmann.Molecule.Section14RecordedFreeReference

/-!
# The first pair of a one-three cluster has no initially fixed end

Before the first pair every recorded cut is Three. Its first such cut
must remove the unique original degree-three atom. An empty prefix would
already require two original degree-three atoms and is impossible. Thus
every fixed end at the first pair was created by an earlier free cut.
This is the free-reference input for actual Choice 2 cluster goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

private theorem recorded_remaining {M : RawIncidence} {st fin : DownState M}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin) :
    fin.remaining = M.proposition1217Remaining st.remaining steps := by
  have remaining {st next : DownState M} {B : Finset M.Atom} (step : M.DownStep st B next) :
      next.remaining = st.remaining \ B := by
    cases step <;> ext a <;>
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.notMem_empty, not_false_eq_true, and_true] <;> tauto
  induction run with
  | nil _ => rfl
  | bookkeeping step empty _ ih => rw [ih, remaining step, empty, Finset.sdiff_empty]
  | cut step _ _ ih => rw [ih, remaining step]; rfl

private theorem unique_three (M : RawIncidence) (joining : M.Atom)
    (others : ∀ a : M.Atom, a ≠ joining → M.degreeIn Finset.univ a = 4)
    (a : M.Atom) (three : M.degreeIn Finset.univ a = 3) : a = joining := by
  by_contra different
  have four := others a different
  omega

/-- In the first-pair prefix of a one-three cluster, the initial three-atom
has already been removed and every surviving port was initially nonfixed. -/
theorem section14_one_three_first_pair_boundary (M : RawIncidence)
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (joining : M.Atom)
    (others : ∀ a : M.Atom, a ≠ joining → M.degreeIn Finset.univ a = 4)
    (R : M.proposition1217Run) (start : R.start = Finset.univ)
    {pre post : List (Finset M.Atom × Finset M.Atom)} {current : DownState M} {A : Finset M.Atom}
    (steps : R.steps = pre ++ (current.remaining, A) :: post)
    (run : M.proposition133DownRecordedRun M.initialDownState pre current)
    (threes : ∀ entry ∈ pre, M.PieceIsThree entry.1 entry.2)
    (pair : M.PieceIsThirtyThreeA current.remaining A) :
    joining ∉ current.remaining ∧
      ∀ port : M.Port, M.portAtom port ∈ current.remaining →
        M.portForm Finset.univ port ≠ .nonemptyEnd .fixed := by
  have removed : joining ∉ current.remaining := by
    cases pre with
    | nil =>
        have state : current.remaining = Finset.univ := recorded_remaining run
        obtain ⟨a, b, different, atoms, _, degreeA, degreeB⟩ := pair.1
        have aMember : a ∈ A := by rw [atoms]; simp
        have bMember : b ∈ A := by rw [atoms]; simp
        have threeA : M.degreeIn Finset.univ a = 3 := by
          rw [← state]
          exact (M.pieceDegree_eq_degreeIn path regular aMember).symm.trans degreeA
        have threeB : M.degreeIn Finset.univ b = 3 := by
          rw [← state]
          exact (M.pieceDegree_eq_degreeIn path regular bMember).symm.trans degreeB
        exact False.elim (different ((unique_three M joining others a threeA).trans
          (unique_three M joining others b threeB).symm))
    | cons entry rest =>
        have firstState : entry.1 = Finset.univ :=
          (R.head entry (by rw [steps, List.cons_append]; rfl)).trans start
        obtain ⟨a, singleton, degree⟩ := threes entry List.mem_cons_self
        have selected : a ∈ entry.2 := by rw [singleton]; exact Finset.mem_singleton_self _
        have initialDegree : M.degreeIn Finset.univ a = 3 := by
          rw [← firstState]
          exact (M.pieceDegree_eq_degreeIn path regular selected).symm.trans degree
        have equal := unique_three M joining others a initialDegree
        exact equal ▸ section14_recorded_down_removed run entry List.mem_cons_self selected
  refine ⟨removed, ?_⟩
  intro port survives fixed
  have different : M.portAtom port ≠ joining := fun equal => removed (equal ▸ survives)
  have four := others (M.portAtom port) different
  have count := M.degreeIn_add_card_fixedPortsIn top bottom Finset.univ (M.portAtom port)
  have selected : port ∈ M.fixedPortsIn Finset.univ (M.portAtom port) :=
    (M.mem_fixedPortsIn _ _ _).mpr ⟨rfl, fixed⟩
  have positive := Finset.card_pos.mpr ⟨port, selected⟩
  omega

end
end Boltzmann.Molecule.RawIncidence
