module

public import Boltzmann.Molecule.Cutting.Section15WeakCharge
public import Boltzmann.Molecule.Cutting.ToyUpAtomAccounting

/-!
# Original cut chronology for Option 1 weak charging

Locked source: arXiv:2408.07818v3, Proposition 15.10(1), page 184.
Ranks are positions in actual original state/cut records, not collision
times or arbitrary orders. A legal UP run derives disjointness and full
coverage. Equal ranks of distinct atoms force a common nonsingleton cut;
thus a charged singleton is genuinely later than its other weak-pair end.
No physical goodness or numerical good-output conclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Forget only the UP control fields, retaining the actual original
surviving carrier and actual cut at each recorded step. -/
def section15OptionOneRecords (M : RawIncidence)
    (steps : List (UpState M × Finset M.Atom)) : List (Finset M.Atom × Finset M.Atom) :=
  steps.map (fun entry => (entry.1.remaining, entry.2))

/-- Every cut in a legal run lies in its original starting carrier. -/
theorem ToyUpRun.section15_cut_subset_start
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun st steps fin) (inv : M.UpInvariant st) :
    ∀ entry ∈ steps, entry.2 ⊆ st.remaining := by
  induction run with
  | nil => simp
  | @cons st next fin C steps step tail ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | later
      · exact toyUpStep_cut_subset step inv
      · exact (ih (step.upInvariant inv) entry later).trans (M.toyUpStep_remaining_subset step)

/-- The original cuts of a real UP execution are pairwise disjoint,
including empty control records. This is derived from actual survivor sets. -/
theorem ToyUpRun.section15_records_disjoint
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun st steps fin) (inv : M.UpInvariant st) :
    (M.section15OptionOneRecords steps).Pairwise (fun first second => Disjoint first.2 second.2) := by
  induction run with
  | nil => exact List.Pairwise.nil
  | @cons st next fin C steps step tail ih =>
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih (step.upInvariant inv)⟩
      intro entry member
      obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
      have inside := tail.section15_cut_subset_start (step.upInvariant inv) old oldMember
      rw [toyUpStep_remaining_eq_sdiff step] at inside
      exact Finset.disjoint_left.mpr (fun _ current later => (Finset.mem_sdiff.mp (inside later)).2 current)

/-- Every removed original atom belongs to one of the actual recorded
cuts. Completeness will make this a partition of the whole input carrier. -/
theorem ToyUpRun.section15_cut_cover
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun st steps fin) {a : M.Atom}
    (initial : a ∈ st.remaining) (gone : a ∉ fin.remaining) :
    ∃ entry ∈ steps, a ∈ entry.2 := by
  induction run with
  | nil => exact False.elim (gone initial)
  | @cons st next fin C steps step tail ih =>
      by_cases current : a ∈ C
      · exact ⟨(st, C), List.mem_cons_self, current⟩
      have survives : a ∈ next.remaining := by
        rw [toyUpStep_remaining_eq_sdiff step]
        exact Finset.mem_sdiff.mpr ⟨initial, current⟩
      obtain ⟨entry, member, contains⟩ := ih survives gone
      exact ⟨entry, List.mem_cons_of_mem _ member, contains⟩

/-- Position in the actual cut list; atoms outside the union receive its
length. Disjointness, not this choice function, establishes uniqueness. -/
def section15OptionOneCutRank (M : RawIncidence)
    (records : List (Finset M.Atom × Finset M.Atom)) (a : M.Atom) : ℕ :=
  if existsIndex : ∃ i : Fin records.length, a ∈ (records.get i).2 then
    (Classical.choose existsIndex).val else records.length

/-- Original atom membership determines its unique actual cut index. -/
theorem section15OptionOne_index_unique
    {records : List (Finset M.Atom × Finset M.Atom)}
    (disjoint : records.Pairwise (fun first second => Disjoint first.2 second.2))
    {i j : Fin records.length} {a : M.Atom}
    (first : a ∈ (records.get i).2) (second : a ∈ (records.get j).2) : i = j := by
  by_contra different
  rcases lt_or_gt_of_ne different with before | after
  · exact Finset.disjoint_left.mp (disjoint.rel_get_of_lt before) first second
  · exact Finset.disjoint_left.mp (disjoint.rel_get_of_lt after) second first

theorem section15OptionOneCutRank_eq
    {records : List (Finset M.Atom × Finset M.Atom)}
    (disjoint : records.Pairwise (fun first second => Disjoint first.2 second.2))
    {i : Fin records.length} {a : M.Atom} (member : a ∈ (records.get i).2) :
    M.section15OptionOneCutRank records a = i.val := by
  have existsIndex : ∃ j : Fin records.length, a ∈ (records.get j).2 := ⟨i, member⟩
  unfold section15OptionOneCutRank
  rw [dite_eq_left existsIndex]
  exact congrArg Fin.val (M.section15OptionOne_index_unique disjoint
    (Classical.choose_spec existsIndex) member)

/-- A non-strict charge comparison becomes genuinely strict when the
later component is a singleton and the two original endpoints differ. -/
theorem section15OptionOneCutRank_lt_of_singleton
    {records : List (Finset M.Atom × Finset M.Atom)}
    (disjoint : records.Pairwise (fun first second => Disjoint first.2 second.2))
    {i j : Fin records.length} {a b : M.Atom}
    (singleton : (records.get i).2 = {a}) (earlierAtom : b ∈ (records.get j).2)
    (different : b ≠ a)
    (comparison : M.section15OptionOneCutRank records b ≤ M.section15OptionOneCutRank records a) :
    j.val < i.val := by
  have aMember : a ∈ (records.get i).2 := singleton.symm ▸ Finset.mem_singleton_self a
  rw [M.section15OptionOneCutRank_eq disjoint earlierAtom,
    M.section15OptionOneCutRank_eq disjoint aMember] at comparison
  have notEqual : j ≠ i := by
    intro equal
    have member := equal ▸ earlierAtom
    rw [singleton] at member
    exact different (Finset.mem_singleton.mp member)
  have notVal : j.val ≠ i.val := fun equal => notEqual (Fin.ext equal)
  omega

/-- Strict cut rank supplies membership of the exact chronological prefix,
with the original earlier state and cut retained together. -/
theorem section15OptionOne_record_mem_prior
    {records : List (Finset M.Atom × Finset M.Atom)}
    {i j : Fin records.length} (earlier : j.val < i.val) :
    records.get j ∈ records.take i.val := by
  have inTake : j.val < (records.take i.val).length := by
    rw [List.length_take]
    exact lt_min earlier j.isLt
  have member := List.get_mem (records.take i.val) ⟨j.val, inTake⟩
  simpa only [List.get_eq_getElem, List.getElem_take] using member

/-- A complete actual UP trace assigns every original atom a valid unique
rank in the same retained chronological records. -/
theorem ToyUpRun.section15_complete_rank
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun M.initialUpState steps fin) (done : fin.remaining = ∅) (a : M.Atom) :
    ∃ i : Fin (M.section15OptionOneRecords steps).length,
      a ∈ ((M.section15OptionOneRecords steps).get i).2 ∧
      M.section15OptionOneCutRank (M.section15OptionOneRecords steps) a = i.val := by
  obtain ⟨entry, member, contains⟩ := run.section15_cut_cover (Finset.mem_univ a)
    (by rw [done]; exact Finset.notMem_empty _)
  have recordMember : (entry.1.remaining, entry.2) ∈ M.section15OptionOneRecords steps :=
    List.mem_map.mpr ⟨entry, member, rfl⟩
  obtain ⟨i, equal⟩ := List.mem_iff_get.mp recordMember
  have atomMember : a ∈ ((M.section15OptionOneRecords steps).get i).2 := by rw [equal]; exact contains
  exact ⟨i, atomMember, M.section15OptionOneCutRank_eq
    (run.section15_records_disjoint M.toyUp_initial_invariant) atomMember⟩

end
end Boltzmann.Molecule.RawIncidence
