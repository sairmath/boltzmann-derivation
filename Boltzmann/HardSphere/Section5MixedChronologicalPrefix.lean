module

public import Boltzmann.Molecule.FiniteTouchRank
public import Mathlib.Data.Fintype.Sum

/-!
# Original C-prefix counts inside the merged C/O chronology

The original ordered C atoms and selected original O indices occur exactly
once in a merged finite enumeration. Counting earlier C positions gives
the literal original C-prefix. A C step advances that prefix once; an O
step leaves it unchanged. These are finite reader identities for the actual
mixed-word construction, not a second source or summation carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical
noncomputable section

variable {c total : ℕ} {O : Type*}
  (events : Fin total ≃ (Fin c ⊕ O))

/-- The number of original C events strictly before a merged prefix end. -/
def cPrefixCount (stop : ℕ) : ℕ :=
  (Finset.univ.filter (fun atom : Fin c => (events.symm (Sum.inl atom)).val < stop)).card

theorem cPrefixCount_le (stop : ℕ) : cPrefixCount events stop ≤ c := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Fintype.card_fin c)

theorem cPrefixCount_zero : cPrefixCount events 0 = 0 := by
  simp [cPrefixCount]

theorem cPrefixCount_terminal : cPrefixCount events total = c := by
  simp only [cPrefixCount, (events.symm _).isLt, Finset.filter_true, Finset.card_univ, Fintype.card_fin]

/-- The counted C events are exactly an initial segment of the original
C schedule, at every merged prefix including zero and the terminal end. -/
theorem cPrefixCount_cut
    (ordered : StrictMono (fun atom : Fin c => events.symm (Sum.inl atom)))
    (stop : ℕ) (atom : Fin c) :
    atom.val < cPrefixCount events stop ↔ (events.symm (Sum.inl atom)).val < stop := by
  let visited := Finset.univ.filter (fun earlier : Fin c => (events.symm (Sum.inl earlier)).val < stop)
  constructor
  · intro before
    by_contra notBefore
    have subset : visited ⊆ Finset.Iio atom := by
      intro earlier member
      apply Finset.mem_Iio.mpr
      apply ordered.lt_iff_lt.mp
      change (events.symm (Sum.inl earlier)).val < (events.symm (Sum.inl atom)).val
      exact lt_of_lt_of_le (Finset.mem_filter.mp member).2 (Nat.le_of_not_gt notBefore)
    have bound := Finset.card_le_card subset
    rw [Fin.card_Iio] at bound
    exact (Nat.not_le_of_lt before) bound
  · intro before
    have subset : Finset.Iic atom ⊆ visited := by
      intro earlier member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (ordered.monotone (Finset.mem_Iic.mp member)) before⟩
    have bound := Finset.card_le_card subset
    rw [Fin.card_Iic] at bound
    exact Nat.lt_of_succ_le bound

/-- At an original C atom, its prefix count is exactly its original index. -/
theorem cPrefixCount_at_C
    (ordered : StrictMono (fun atom : Fin c => events.symm (Sum.inl atom)))
    (atom : Fin c) : cPrefixCount events (events.symm (Sum.inl atom)).val = atom.val := by
  have same : Finset.univ.filter (fun earlier : Fin c =>
      (events.symm (Sum.inl earlier)).val < (events.symm (Sum.inl atom)).val) = Finset.Iio atom := by
    ext earlier
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ordered.lt_iff_lt
  rw [cPrefixCount, same, Fin.card_Iio]

/-- The merged step at a C atom adds exactly that SAME original atom. -/
theorem cPrefixCount_after_C (atom : Fin c) :
    cPrefixCount events ((events.symm (Sum.inl atom)).val + 1) =
      cPrefixCount events (events.symm (Sum.inl atom)).val + 1 := by
  let before := Finset.univ.filter (fun earlier : Fin c =>
    (events.symm (Sum.inl earlier)).val < (events.symm (Sum.inl atom)).val)
  have fresh : atom ∉ before := by simp [before]
  have same : Finset.univ.filter (fun earlier : Fin c =>
      (events.symm (Sum.inl earlier)).val < (events.symm (Sum.inl atom)).val + 1) =
      insert atom before := by
    ext earlier
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, before]
    constructor
    · intro beforeNext
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ beforeNext) with less | equal
      · exact Or.inr less
      · exact Or.inl (Sum.inl.inj (events.symm.injective (Fin.ext equal)))
    · rintro (rfl | less)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt less
  unfold cPrefixCount
  rw [same, Finset.card_insert_of_notMem fresh]

/-- Inserting an O event does not advance the original C-prefix at all. -/
theorem cPrefixCount_after_O (overlap : O) :
    cPrefixCount events ((events.symm (Sum.inr overlap)).val + 1) =
      cPrefixCount events (events.symm (Sum.inr overlap)).val := by
  unfold cPrefixCount
  congr 1
  ext atom
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro beforeNext
    have different : (events.symm (Sum.inl atom)).val ≠ (events.symm (Sum.inr overlap)).val := by
      intro equal
      have impossible := events.symm.injective (Fin.ext equal)
      cases impossible
    omega
  · exact Nat.lt_succ_of_lt

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
