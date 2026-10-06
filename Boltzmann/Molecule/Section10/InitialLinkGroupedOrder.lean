module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Constructed ordering by consecutive initial-link components

Source: the component enumeration in Proposition 10.1, printed page 96.
Sorting the literal finite vertex list constructs a bijective enumeration
whose component labels are monotone. An actual change of component along
successive vertices can occur at most once per nonterminal label.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

noncomputable section

/-- Enumerate any finite carrier by consecutive fibers of an ordered label.
This constructs the grouping order; no measurable or compatible selection
is assumed. -/
theorem exists_initialLinkGroupedEnumeration
    {V C : Type*} [Fintype V] [LinearOrder C] (component : V → C) :
    ∃ order : Fin (Fintype.card V) ≃ V, Monotone (component ∘ order) := by
  classical
  let relation : V → V → Prop := fun first second => component first ≤ component second
  letI : Std.Total relation := ⟨fun first second => le_total _ _⟩
  letI : IsTrans V relation := ⟨fun _ _ _ first second => first.trans second⟩
  letI : Std.Refl relation := ⟨fun _ => le_rfl⟩
  let ordered := List.insertionSort relation (Finset.univ : Finset V).toList
  have length : ordered.length = Fintype.card V := by
    simp only [ordered, List.length_insertionSort, Finset.length_toList, Finset.card_univ]
  have noDuplicates : ordered.Nodup :=
    (List.perm_insertionSort relation _).nodup_iff.mpr (Finset.nodup_toList _)
  have exhaustive : ∀ vertex : V, vertex ∈ ordered := by
    intro vertex
    apply (List.perm_insertionSort relation _).mem_iff.mpr
    exact Finset.mem_toList.mpr (Finset.mem_univ vertex)
  let enumeration : Fin ordered.length ≃ V :=
    List.Nodup.getEquivOfForallMemList ordered noDuplicates exhaustive
  refine ⟨(finCongr length.symm).trans enumeration, ?_⟩
  intro first second orderedIndices
  have sorted : ordered.Pairwise relation := List.pairwise_insertionSort relation _
  apply sorted.rel_get_of_le
  exact orderedIndices

/-- Actual consecutive steps at which an ordered finite component label
changes. The last vertex contributes no step. -/
def initialLinkOrderExits {n k : ℕ} (component : Fin n → Fin k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun first => ∃ bound : first.val + 1 < n,
    component first ≠ component ⟨first.val + 1, bound⟩)

theorem initialLinkOrderExits_strictMono {n k : ℕ}
    (component : Fin n → Fin k) (ordered : Monotone component) :
    StrictMonoOn component (initialLinkOrderExits component) := by
  classical
  intro first belongs second _secondBelongs indices
  obtain ⟨bound, different⟩ := (Finset.mem_filter.mp belongs).2
  have step : component first < component ⟨first.val + 1, bound⟩ :=
    lt_of_le_of_ne (ordered (show first.val ≤ first.val + 1 from Nat.le_succ _)) different
  exact step.trans_le (ordered (by simp only [Fin.le_iff_val_le_val]; omega))

/-- The q+1 close components of an original tree create at most q changes
between consecutive vertices in the constructed grouped order. -/
theorem initialLinkOrderExits_card_le {n k : ℕ}
    (component : Fin n → Fin k) (ordered : Monotone component) :
    (initialLinkOrderExits component).card ≤ k - 1 := by
  classical
  by_cases nonempty : 0 < n
  · let last : Fin n := ⟨n - 1, by omega⟩
    have imageBound : (initialLinkOrderExits component).image component ⊆
        Finset.Iio (component last) := by
      intro color belongs
      obtain ⟨first, exit, rfl⟩ := Finset.mem_image.mp belongs
      obtain ⟨bound, different⟩ := (Finset.mem_filter.mp exit).2
      have step : component first < component ⟨first.val + 1, bound⟩ :=
        lt_of_le_of_ne (ordered (show first.val ≤ first.val + 1 from Nat.le_succ _)) different
      apply Finset.mem_Iio.mpr
      exact step.trans_le (ordered (by simp only [Fin.le_iff_val_le_val, last]; omega))
    calc
      (initialLinkOrderExits component).card =
          ((initialLinkOrderExits component).image component).card :=
        (Finset.card_image_of_injOn
          (initialLinkOrderExits_strictMono component ordered).injOn).symm
      _ ≤ (Finset.Iio (component last)).card := Finset.card_le_card imageBound
      _ = (component last).val := Fin.card_Iio _
      _ ≤ k - 1 := by have := (component last).isLt; omega
  · have zero : n = 0 := by omega
    subst n
    have empty : initialLinkOrderExits component = ∅ := by
      ext first
      exact Fin.elim0 first
    simp only [empty, Finset.card_empty, Nat.zero_le]

end

end Boltzmann.Molecule.Section10
