module

public import Boltzmann.Molecule.Section14DescendantPrefixCounts

/-!
# Proposition 14.4: parameters at the actual inherited prefix positions

The child reads only the original parameter entries at its inherited
positions. The previous-prefix and current-step readers agree literally,
so the original finite recursion can be compared without a permutation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical
noncomputable section

variable (source : MoleculeData) (hWF : source.WellFormed) (child : source.incidence.Atom)
    (original : source.incidence.Definition73AtomLinearization)

/-- Enlarging the original prefix never removes an inherited child step. -/
theorem inheritedPrefixCount_monotone : Monotone (inheritedPrefixCount source hWF child original) := by
  intro first second ordered
  apply Finset.card_le_card
  intro index member
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp member).2 ordered⟩

/-- The actual child-prefix parameter family, read from the same original entries. -/
def inheritedPrefixParameters {X : Type*} (count : ℕ) (values : Fin count → X) :
    Fin (inheritedPrefixCount source hWF child original count) → X := fun index =>
  let localIndex : Fin (molecule source hWF child).incidence.atomCount :=
    ⟨index.val, Nat.lt_of_lt_of_le index.isLt (inheritedPrefixCount_le source hWF child original count)⟩
  values ⟨(inheritedScheduleEmbedding source hWF child original localIndex).val,
    (inheritedPrefixCount_mem_iff source hWF child original count localIndex).mpr index.isLt⟩

/-- Reading an earlier child entry after an original successor step gives
exactly the same value as first restricting to the previous original prefix. -/
theorem inheritedPrefixParameters_previous {X : Type*} (count : ℕ) (values : Fin (count + 1) → X)
    (index : Fin (inheritedPrefixCount source hWF child original count)) :
    inheritedPrefixParameters source hWF child original (count + 1) values
      ⟨index.val, Nat.lt_of_lt_of_le index.isLt
        (inheritedPrefixCount_monotone source hWF child original (Nat.le_succ count))⟩ =
      inheritedPrefixParameters source hWF child original count (fun earlier => values earlier.castSucc) index := rfl

/-- At an original step belonging to the child, its newly appended child
entry is exactly the original last parameter triple (or clock entry). -/
theorem inheritedPrefixParameters_current {X : Type*}
    (index : Fin (molecule source hWF child).incidence.atomCount)
    (values : Fin ((inheritedScheduleEmbedding source hWF child original index).val + 1) → X) :
    inheritedPrefixParameters source hWF child original
      ((inheritedScheduleEmbedding source hWF child original index).val + 1) values
      ⟨index.val, by rw [inheritedPrefixCount_after_index]; exact Nat.lt_succ_self _⟩ =
        values (Fin.last (inheritedScheduleEmbedding source hWF child original index).val) := rfl

end
end Boltzmann.Molecule.Section14DescendantSubmolecule
