module

public import Boltzmann.Estimates.Prop1217OriginalWeakAtomGood
public import Boltzmann.Estimates.Prop1215ActualRegionalSingletonComposition
public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Count original physical weak atoms in their actual singleton tally

Completeness locates the step cutting each original atom. Regional
Three/Four singleton shape makes the step map injective, and the original
velocity witnesses make every chosen step good. Thus the original weak
atom count is paid by the same tally's original-D good count, without a
bounded-fibre or goodness-witness record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem uncut_remains {M : RawIncidence} (S : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) (n : M.Atom)
    (alive : n ∈ S) (uncut : ∀ sa ∈ steps, n ∉ sa.2) :
    n ∈ M.proposition1217Remaining S steps := by
  induction steps generalizing S with
  | nil => exact alive
  | cons sa rest ih =>
      change n ∈ M.proposition1217Remaining (S \ sa.2) rest
      exact ih _ (Finset.mem_sdiff.mpr ⟨alive, uncut sa List.mem_cons_self⟩)
        (fun sb member => uncut sb (List.mem_cons_of_mem _ member))

/-- Every original atom of a complete tally's start is cut in one of its
actual recorded steps. -/
theorem q1217_tally_atom_cut {M : RawIncidence} (T : M.proposition1217Tally)
    (n : M.Atom) (member : n ∈ T.start) : ∃ sa ∈ T.steps, n ∈ sa.2 := by
  classical
  by_contra absent
  have uncut : ∀ sa ∈ T.steps, n ∉ sa.2 := by
    intro sa inSteps inPiece
    exact absent ⟨sa, inSteps, inPiece⟩
  have alive := uncut_remains T.start T.steps n member uncut
  rw [T.complete] at alive
  exact Finset.notMem_empty n alive

/-- Every original weak atom in a region cut only as Three/Four
singletons contributes a different good step under the same original D. -/
theorem q1217_original_weak_atom_count_le_good
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally) (V : Finset M.Atom)
    (inside : V ⊆ T.start) (shapes : q1215SingletonsOn M T.steps V) :
    (M.definition1216WeaklyDegenerateAtoms D V).card ≤ T.goodCount D := by
  classical
  let weak := M.definition1216WeaklyDegenerateAtoms D V
  have witness (n : M.Atom) (member : n ∈ weak) :
      ∃ sa ∈ T.steps, sa.2 = {n} ∧ M.IsGoodPiece sa.1 sa.2 D := by
    obtain ⟨inV, degenerate⟩ := definition1216_mem_weaklyDegenerateAtoms.mp member
    obtain ⟨sa, inSteps, inPiece⟩ := q1217_tally_atom_cut T n (inside inV)
    have finish (single : sa.2 = {n})
        (degree : M.pieceDegree sa.1 sa.2 n = 3 ∨ M.pieceDegree sa.1 sa.2 n = 4) :
        ∃ sb ∈ T.steps, sb.2 = {n} ∧ M.IsGoodPiece sb.1 sb.2 D := by
      refine ⟨sa, inSteps, single, ?_⟩
      rw [single] at degree ⊢
      exact q1217_original_weak_atom_singleton_good path acyclic top bottom D sa.1 n degenerate degree
    rcases shapes sa inSteps n inV inPiece with ⟨a, single, degree⟩ | ⟨a, single, degree⟩
    · have equal : n = a := Finset.mem_singleton.mp (single ▸ inPiece)
      subst a
      exact finish single (Or.inl degree)
    · have equal : n = a := Finset.mem_singleton.mp (single ▸ inPiece)
      subst a
      exact finish single (Or.inr degree)
  let step (n : M.Atom) := if member : n ∈ weak then Classical.choose (witness n member) else (∅, ∅)
  have facts (n : M.Atom) (member : n ∈ weak) :
      step n ∈ T.steps ∧ (step n).2 = {n} ∧ M.IsGoodPiece (step n).1 (step n).2 D := by
    simpa only [step, dite_eq_left member] using Classical.choose_spec (witness n member)
  have injective : Set.InjOn step (weak : Set M.Atom) := by
    intro a ha b hb equal
    apply Finset.singleton_inj.mp
    exact (facts a ha).2.1.symm.trans ((congrArg Prod.snd equal).trans (facts b hb).2.1)
  have count : (weak.image step).card ≤ T.goodCount D := by
    apply q1217_card_le_goodCount (R := T.toproposition1217Run)
    · intro sa member
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp member
      exact (facts n hn).1
    · intro sa member
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp member
      exact (facts n hn).2.2
  exact (Finset.card_image_of_injOn injective).symm.trans_le count

end Boltzmann.HardSphere
