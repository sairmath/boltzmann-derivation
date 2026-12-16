module

public import Boltzmann.Molecule.Cutting.Section15OptionOneChronology
public import Boltzmann.Molecule.Cutting.Section15Select2MacroDegree

/-!
# Option 1: decode the actual UP chronology to original atoms

Locked source: arXiv:2408.07818v3, Proposition 15.10(1), pages 184--185.
The decoder used for the actual working free macro is the already proved
`section15Select2MacroAtomEquiv`, not an arbitrary output correspondence.
The generic lemmas below apply to that equivalence. Exterior original
atoms are retained in every pre-cut state. Survivor equations, chronology,
disjointness, and rank are proved; physical piece readers are not replaced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M N : RawIncidence} {A : Finset M.Atom}

def section15OptionOneDecodeSet (e : N.Atom ≃ M.AtomIn A) (C : Finset N.Atom) : Finset M.Atom :=
  C.image (fun a => (e a).val)

theorem section15OptionOneDecode_injective (e : N.Atom ≃ M.AtomIn A) :
    Function.Injective (fun a => (e a).val) := fun _ _ same => e.injective (Subtype.ext same)

theorem section15OptionOneDecodeSet_subset (e : N.Atom ≃ M.AtomIn A) (C : Finset N.Atom) :
    section15OptionOneDecodeSet e C ⊆ A := by
  intro a member
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
  exact (e b).property

@[simp] theorem section15OptionOneDecodeSet_univ (e : N.Atom ≃ M.AtomIn A) :
    section15OptionOneDecodeSet e Finset.univ = A := by
  apply Finset.Subset.antisymm (section15OptionOneDecodeSet_subset e _)
  intro a member
  exact Finset.mem_image.mpr ⟨e.symm ⟨a, member⟩, Finset.mem_univ _,
    congrArg Subtype.val (e.apply_symm_apply ⟨a, member⟩)⟩

@[simp] theorem section15OptionOneDecodeSet_empty (e : N.Atom ≃ M.AtomIn A) :
    section15OptionOneDecodeSet e ∅ = ∅ := Finset.image_empty _

theorem section15OptionOneDecodeSet_card (e : N.Atom ≃ M.AtomIn A) (C : Finset N.Atom) :
    (section15OptionOneDecodeSet e C).card = C.card :=
  Finset.card_image_of_injective C (section15OptionOneDecode_injective e)

/-- The actual original surviving atoms: untouched exterior atoms plus
the surviving atoms of the detached central free working molecule. -/
def section15OptionOneDecodeState (e : N.Atom ≃ M.AtomIn A) (C : Finset N.Atom) : Finset M.Atom :=
  (Finset.univ \ A) ∪ section15OptionOneDecodeSet e C

@[simp] theorem section15OptionOneDecodeState_univ (e : N.Atom ≃ M.AtomIn A) :
    section15OptionOneDecodeState e Finset.univ = Finset.univ := by
  simp [section15OptionOneDecodeState]

@[simp] theorem section15OptionOneDecodeState_empty (e : N.Atom ≃ M.AtomIn A) :
    section15OptionOneDecodeState e ∅ = Finset.univ \ A := by
  simp [section15OptionOneDecodeState]

theorem section15OptionOneDecodeState_sdiff (e : N.Atom ≃ M.AtomIn A)
    (S C : Finset N.Atom) :
    section15OptionOneDecodeState e (S \ C) =
      section15OptionOneDecodeState e S \ section15OptionOneDecodeSet e C := by
  have imageEq := Finset.image_sdiff S C (section15OptionOneDecode_injective e)
  change (Finset.univ \ A) ∪ (S \ C).image (fun a => (e a).val) = _
  rw [imageEq]
  ext a
  have inside := section15OptionOneDecodeSet_subset e C (x := a)
  simp only [section15OptionOneDecodeState, section15OptionOneDecodeSet, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_univ, true_and] at *
  tauto

def section15OptionOneDecodedRecords (e : N.Atom ≃ M.AtomIn A)
    (steps : List (UpState N × Finset N.Atom)) : List (Finset M.Atom × Finset M.Atom) :=
  steps.map (fun entry => (section15OptionOneDecodeState e entry.1.remaining,
    section15OptionOneDecodeSet e entry.2))

/-- A literal original state/cut trace. This records only exact survivor
bookkeeping, not an assumed degree, shape, or output count. -/
inductive Section15OptionOneOriginalTrace (M : RawIncidence) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil (S) : Section15OptionOneOriginalTrace M S [] S
  | cons {S C T : Finset M.Atom} {rest : List (Finset M.Atom × Finset M.Atom)}
      (subset : C ⊆ S) (tail : Section15OptionOneOriginalTrace M (S \ C) rest T) :
      Section15OptionOneOriginalTrace M S ((S, C) :: rest) T

theorem ToyUpRun.section15_decoded_trace (e : N.Atom ≃ M.AtomIn A)
    {st fin : UpState N} {steps : List (UpState N × Finset N.Atom)}
    (run : N.ToyUpRun st steps fin) (inv : N.UpInvariant st) :
    M.Section15OptionOneOriginalTrace (section15OptionOneDecodeState e st.remaining)
      (section15OptionOneDecodedRecords e steps) (section15OptionOneDecodeState e fin.remaining) := by
  induction run with
  | nil => exact .nil _
  | @cons st next fin C steps step tail ih =>
    apply Section15OptionOneOriginalTrace.cons
    · exact (Finset.image_subset_image (toyUpStep_cut_subset step inv)).trans
        (Finset.subset_union_right)
    · have nextState : section15OptionOneDecodeState e next.remaining =
          section15OptionOneDecodeState e st.remaining \ section15OptionOneDecodeSet e C := by
        rw [toyUpStep_remaining_eq_sdiff step, section15OptionOneDecodeState_sdiff]
      simpa only [nextState, section15OptionOneDecodedRecords] using ih (step.upInvariant inv)

theorem ToyUpRun.section15_decoded_disjoint (e : N.Atom ≃ M.AtomIn A)
    {st fin : UpState N} {steps : List (UpState N × Finset N.Atom)}
    (run : N.ToyUpRun st steps fin) (inv : N.UpInvariant st) :
    (section15OptionOneDecodedRecords e steps).Pairwise
      (fun first second => Disjoint first.2 second.2) := by
  have old := run.section15_records_disjoint inv
  rw [section15OptionOneRecords, List.pairwise_map] at old
  rw [section15OptionOneDecodedRecords, List.pairwise_map]
  exact old.imp (fun disjoint => (Finset.disjoint_image (section15OptionOneDecode_injective e)).mpr disjoint)

/-- Every original base atom has a unique actual decoded cut position.
Its rank is usable directly by the original-carrier weak-test profile. -/
theorem ToyUpRun.section15_decoded_complete_rank (e : N.Atom ≃ M.AtomIn A)
    {fin : UpState N} {steps : List (UpState N × Finset N.Atom)}
    (run : N.ToyUpRun N.initialUpState steps fin) (done : fin.remaining = ∅)
    (a : M.AtomIn A) :
    ∃ i : Fin (section15OptionOneDecodedRecords e steps).length,
      a.val ∈ ((section15OptionOneDecodedRecords e steps).get i).2 ∧
      M.section15OptionOneCutRank (section15OptionOneDecodedRecords e steps) a.val = i.val := by
  obtain ⟨entry, member, contains⟩ := run.section15_cut_cover (a := e.symm a)
    (Finset.mem_univ _) (by rw [done]; exact Finset.notMem_empty _)
  have decodedMember : (section15OptionOneDecodeState e entry.1.remaining,
      section15OptionOneDecodeSet e entry.2) ∈ section15OptionOneDecodedRecords e steps :=
    List.mem_map.mpr ⟨entry, member, rfl⟩
  obtain ⟨i, equal⟩ := List.mem_iff_get.mp decodedMember
  have atomMember : a.val ∈ ((section15OptionOneDecodedRecords e steps).get i).2 := by
    rw [equal]
    exact Finset.mem_image.mpr ⟨e.symm a, contains, congrArg Subtype.val (e.apply_symm_apply a)⟩
  exact ⟨i, atomMember, M.section15OptionOneCutRank_eq
    (run.section15_decoded_disjoint e N.toyUp_initial_invariant) atomMember⟩

end
end Boltzmann.Molecule.RawIncidence
