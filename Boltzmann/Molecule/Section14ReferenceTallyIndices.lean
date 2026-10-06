module

public import Boltzmann.Molecule.Section14ReferenceNearFar

/-!
# Original block references have their actual whole-tally indices

The same concatenation record adds one shared prefix length to every
reference index in a block. Only indices are embedded: a block's first
reference is not reclassified as a later reference merely because earlier
blocks exist. Its original fixed/nonserial hypotheses stay unchanged.
Section 14 uses these indices in the existing native terminal-order law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- The SAME complete tally contains every recorded block reference at a
shared prefix offset, preserving the within-block strict chronology. -/
theorem section14_reference_tally_indices {M : RawIncidence} {n : ℕ}
    (blocks : Fin n → M.proposition1217Run) (tally : M.proposition1217Tally)
    (record : tally.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (index : Fin n) :
    ∃ offset : ℕ, ∀ ref : Section14FreeReference M (blocks index).steps,
      tally.steps[offset + ref.before.length]? = some (ref.remaining, {ref.creator}) := by
  have member : (blocks index).steps ∈ (List.ofFn fun i => (blocks i).steps) :=
    List.mem_ofFn.mpr ⟨index, rfl⟩
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp member
  have whole : tally.steps = before.flatten ++ (blocks index).steps ++ after.flatten := by
    rw [record, split, List.flatten_append, List.flatten_cons, List.append_assoc]
  refine ⟨before.flatten.length, ?_⟩
  intro ref
  have expanded : tally.steps = before.flatten ++
      (ref.before ++ (ref.remaining, {ref.creator}) :: ref.after) ++ after.flatten :=
    whole.trans (congrArg (fun rows => before.flatten ++ rows ++ after.flatten) ref.record)
  rw [expanded]
  simp only [List.append_assoc, List.cons_append]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

end
end Boltzmann.Molecule.RawIncidence
