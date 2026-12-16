module

public import Boltzmann.Molecule.Section14DescendantSchedule
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Proposition 14.4: actual child counts inside an original prefix

Original child steps may interleave with the other branch. These counts
identify the precise inherited child prefix without rearranging the
original schedule or assuming source invariance under a permutation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical
noncomputable section

variable (source : MoleculeData) (hWF : source.WellFormed) (child : source.incidence.Atom)
    (original : source.incidence.Definition73AtomLinearization)

/-- Number of actual child atoms among the first original count positions. -/
def inheritedPrefixCount (count : ℕ) : ℕ :=
  (Finset.univ.filter (fun index => (inheritedScheduleEmbedding source hWF child original index).val < count)).card

/-- Every original prefix selects an initial segment of the inherited
child schedule, with precisely this length. -/
theorem inheritedPrefixCount_mem_iff (count : ℕ)
    (index : Fin (molecule source hWF child).incidence.atomCount) :
    (inheritedScheduleEmbedding source hWF child original index).val < count ↔
      index.val < inheritedPrefixCount source hWF child original count := by
  let e := inheritedScheduleEmbedding source hWF child original
  let selected := Finset.univ.filter (fun index => (e index).val < count)
  constructor
  · intro before
    have subset : Finset.Iic index ⊆ selected := by
      intro earlier member
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact lt_of_le_of_lt (e.monotone (Finset.mem_Iic.mp member)) before
    have card := Finset.card_le_card subset
    rw [Fin.card_Iic] at card
    change index.val + 1 ≤ inheritedPrefixCount source hWF child original count at card
    omega
  · intro less
    by_contra notBefore
    have subset : selected ⊆ Finset.Iio index := by
      intro earlier member
      apply Finset.mem_Iio.mpr
      by_contra notEarlier
      exact notBefore (lt_of_le_of_lt (e.monotone (le_of_not_gt notEarlier))
        (Finset.mem_filter.mp member).2)
    have card := Finset.card_le_card subset
    rw [Fin.card_Iio] at card
    change inheritedPrefixCount source hWF child original count ≤ index.val at card
    omega

/-- The inherited count is always a valid bound for the actual child. -/
theorem inheritedPrefixCount_le (count : ℕ) :
    inheritedPrefixCount source hWF child original count ≤ (molecule source hWF child).incidence.atomCount := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_fin _)

/-- Before an inherited step, exactly its earlier child steps have occurred. -/
theorem inheritedPrefixCount_at_index (index : Fin (molecule source hWF child).incidence.atomCount) :
    inheritedPrefixCount source hWF child original
      (inheritedScheduleEmbedding source hWF child original index).val = index.val := by
  unfold inheritedPrefixCount
  have selected : Finset.univ.filter (fun earlier =>
      (inheritedScheduleEmbedding source hWF child original earlier).val <
        (inheritedScheduleEmbedding source hWF child original index).val) = Finset.Iio index := by
    ext earlier
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact (inheritedScheduleEmbedding source hWF child original).lt_iff_lt
  rw [selected, Fin.card_Iio]

/-- After an inherited step the child prefix grows by exactly one. -/
theorem inheritedPrefixCount_after_index (index : Fin (molecule source hWF child).incidence.atomCount) :
    inheritedPrefixCount source hWF child original
      ((inheritedScheduleEmbedding source hWF child original index).val + 1) = index.val + 1 := by
  unfold inheritedPrefixCount
  have selected : Finset.univ.filter (fun earlier =>
      (inheritedScheduleEmbedding source hWF child original earlier).val <
        (inheritedScheduleEmbedding source hWF child original index).val + 1) = Finset.Iic index := by
    ext earlier
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Nat.lt_add_one_iff]
    exact (inheritedScheduleEmbedding source hWF child original).le_iff_le
  rw [selected, Fin.card_Iic]

/-- An original step outside this actual branch leaves its child prefix unchanged. -/
theorem inheritedPrefixCount_of_missing (count : ℕ)
    (missing : ∀ index, (inheritedScheduleEmbedding source hWF child original index).val ≠ count) :
    inheritedPrefixCount source hWF child original (count + 1) = inheritedPrefixCount source hWF child original count := by
  unfold inheritedPrefixCount
  congr 1
  ext index
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have different := missing index
  omega

/-- The complete original schedule includes the complete actual child. -/
theorem inheritedPrefixCount_full : inheritedPrefixCount source hWF child original source.incidence.atomCount =
    (molecule source hWF child).incidence.atomCount := by
  unfold inheritedPrefixCount
  simp only [Fin.is_lt, Finset.filter_true, Finset.card_fin]

end
end Boltzmann.Molecule.Section14DescendantSubmolecule
