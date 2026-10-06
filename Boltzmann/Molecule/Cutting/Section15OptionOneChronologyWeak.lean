module

public import Boltzmann.Molecule.Cutting.Section15OptionOneChronologyOriginal
public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakCounts

/-!
# Option 1: an ordinary weak-charge target has an actual earlier partner

Locked source: arXiv:2408.07818v3, Proposition 15.10(1), page 185.
An original target outside the constructed exception set is cut as an
actual three singleton. A distinct weak-pair endpoint whose actual rank
is no larger is therefore in the literal prior cut records. No physical
goodness criterion, weak inequality, or output-reader correspondence is
assumed or concluded by this chronological bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M N : RawIncidence} {A : Finset M.Atom}

/-- A nonexceptional original target is cut by a genuine singleton, at
the same recorded position as its source three piece. -/
theorem ToyUpRun.section15_decoded_ordinary_singleton (e : N.Atom ≃ M.AtomIn A)
    {fin : UpState N} {steps : List (UpState N × Finset N.Atom)}
    (run : N.ToyUpRun N.initialUpState steps fin) (done : fin.remaining = ∅)
    (a : M.AtomIn A)
    (ordinary : a.val ∉ section15OptionOneDecodeSet e (N.section15OptionOneExceptionalAtoms steps)) :
    ∃ i : Fin (section15OptionOneDecodedRecords e steps).length,
      ((section15OptionOneDecodedRecords e steps).get i).2 = {a.val} ∧
      M.section15OptionOneCutRank (section15OptionOneDecodedRecords e steps) a.val = i.val ∧
      ∃ entry ∈ steps, N.PieceIsThree entry.1.remaining entry.2 ∧
        (section15OptionOneDecodedRecords e steps).get i =
          (section15OptionOneDecodeState e entry.1.remaining, section15OptionOneDecodeSet e entry.2) := by
  have sourceOrdinary : e.symm a ∉ N.section15OptionOneExceptionalAtoms steps := by
    intro member
    exact ordinary (Finset.mem_image.mpr ⟨e.symm a, member, congrArg Subtype.val (e.apply_symm_apply a)⟩)
  obtain ⟨entry, member, singleton, three⟩ := run.section15_three_of_not_exceptional done sourceOrdinary
  have recordMember : (section15OptionOneDecodeState e entry.1.remaining,
      section15OptionOneDecodeSet e entry.2) ∈ section15OptionOneDecodedRecords e steps :=
    List.mem_map.mpr ⟨entry, member, rfl⟩
  obtain ⟨i, equal⟩ := List.mem_iff_get.mp recordMember
  have singleton' : ((section15OptionOneDecodedRecords e steps).get i).2 = {a.val} := by
    rw [equal]
    simp only [section15OptionOneDecodeSet, singleton, Finset.image_singleton,
      e.apply_symm_apply]
  have atomMember : a.val ∈ ((section15OptionOneDecodedRecords e steps).get i).2 := by
    rw [singleton']; exact Finset.mem_singleton_self _
  exact ⟨i, singleton', M.section15OptionOneCutRank_eq
    (run.section15_decoded_disjoint e N.toyUp_initial_invariant) atomMember,
    entry, member, three, equal⟩

/-- A distinct endpoint of an actual weak pair is in the exact prior
original records when charging selects an ordinary singleton target.
The non-strict rank comparison is the one proved by WeakCharge. -/
theorem ToyUpRun.section15_decoded_partner_mem_prior (e : N.Atom ≃ M.AtomIn A)
    {fin : UpState N} {steps : List (UpState N × Finset N.Atom)}
    (run : N.ToyUpRun N.initialUpState steps fin) (done : fin.remaining = ∅)
    (a b : M.AtomIn A) (different : b.val ≠ a.val)
    (ordinary : a.val ∉ section15OptionOneDecodeSet e (N.section15OptionOneExceptionalAtoms steps))
    (comparison : M.section15OptionOneCutRank (section15OptionOneDecodedRecords e steps) b.val ≤
      M.section15OptionOneCutRank (section15OptionOneDecodedRecords e steps) a.val) :
    ∃ i : Fin (section15OptionOneDecodedRecords e steps).length,
      ((section15OptionOneDecodedRecords e steps).get i).2 = {a.val} ∧
      M.section15OptionOneCutRank (section15OptionOneDecodedRecords e steps) a.val = i.val ∧
      ∃ earlier ∈ (section15OptionOneDecodedRecords e steps).take i.val, b.val ∈ earlier.2 := by
  obtain ⟨i, singleton, rank, _⟩ := run.section15_decoded_ordinary_singleton e done a ordinary
  obtain ⟨j, earlierAtom, _⟩ := run.section15_decoded_complete_rank e done b
  have before := M.section15OptionOneCutRank_lt_of_singleton
    (run.section15_decoded_disjoint e N.toyUp_initial_invariant) singleton earlierAtom different comparison
  exact ⟨i, singleton, rank, _, M.section15OptionOne_record_mem_prior before, earlierAtom⟩

end
end Boltzmann.Molecule.RawIncidence
