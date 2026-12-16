module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Fin

/-!
# Section 15 trees: positions in a list of at most singletons

Source: arXiv:2408.07818v3, Definition 8.16 (printed page 74): the
components of the current molecule are kept in `≺cut` order, and a cut
output without atoms is not a component.  The legacy components produced by
a native cutting tree are `l.flatMap f` for the list `l` of its leaves, where
`f` sends an atom-free leaf to `[]` and any other leaf to its one legacy
component.

This module records the bookkeeping of positions in such a list: the leaf
at index `i` with `f l[i] = [x]` sits at position `((l.take i).flatMap f).length`,
the components listed before it are those of the earlier leaves, positions
increase with the index, and every position comes from one index.  It also
counts a filtered list by the indices that pass the filter.

Nonclaims: purely list combinatorics; no molecule is involved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

namespace ListPositions

variable {α β : Type*}

/-- A filtered list is counted by the indices that pass the filter. -/
theorem length_filter_eq_card (l : List α) (p : α → Prop) {_ : DecidablePred p} :
    (l.filter p).length = (Finset.univ.filter fun i : Fin l.length => p l[i]).card := by
  conv_lhs => rw [← List.ofFn_getElem (xs := l), List.ofFn_eq_map]
  rw [List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext i
  simp

/-- A filtered range is counted by the filtered `Finset.range`. -/
theorem length_filter_range_eq_card (n : ℕ) (p : ℕ → Prop) {_ : DecidablePred p} :
    ((List.range n).filter p).length = ((Finset.range n).filter p).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1
  ext j
  simp [List.mem_range]

variable (f : α → List β)

theorem flatMap_split (l : List α) {i : ℕ} (hi : i < l.length) :
    l.flatMap f = (l.take i).flatMap f ++ (f l[i] ++ (l.drop (i + 1)).flatMap f) := by
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  rw [List.flatMap_append, List.flatMap_cons]

/-- The one component of a leaf sits after the components of the earlier
leaves. -/
theorem getElem?_flatMap_pos (l : List α) {i : ℕ} (hi : i < l.length) {x : β}
    (hx : f l[i] = [x]) : (l.flatMap f)[((l.take i).flatMap f).length]? = some x := by
  rw [flatMap_split f l hi, hx, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

/-- The components listed before it are those of the earlier leaves. -/
theorem take_flatMap_pos (l : List α) {i : ℕ} (hi : i < l.length) :
    (l.flatMap f).take ((l.take i).flatMap f).length = (l.take i).flatMap f := by
  rw [flatMap_split f l hi, List.take_left]

theorem length_flatMap_take_mono (l : List α) {i i' : ℕ} (h : i ≤ i') :
    ((l.take i).flatMap f).length ≤ ((l.take i').flatMap f).length := by
  have hsplit : l.take i' = l.take i ++ (l.take i').drop i := by
    have h1 := (List.take_append_drop i (l.take i')).symm
    rw [List.take_take, Nat.min_eq_left h] at h1
    exact h1
  rw [hsplit, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- Positions increase with the index. -/
theorem pos_lt (l : List α) {i i' : ℕ} (hii' : i < i') (hi : i < l.length) {x : β}
    (hx : f l[i] = [x]) :
    ((l.take i).flatMap f).length < ((l.take i').flatMap f).length := by
  have hle := length_flatMap_take_mono f l (i := i + 1) (i' := i') (by omega)
  have hsucc : ((l.take (i + 1)).flatMap f).length = ((l.take i).flatMap f).length + 1 := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, hx, List.length_singleton]
  omega

/-- Every position comes from one index whose leaf has a component. -/
theorem exists_pos_of_lt (hf : ∀ a, (f a).length ≤ 1) :
    ∀ (l : List α) {j : ℕ}, j < (l.flatMap f).length →
      ∃ i, ∃ hi : i < l.length, ∃ x, f l[i] = [x] ∧ ((l.take i).flatMap f).length = j
  | [], j, hj => by simp at hj
  | a :: rest, j, hj => by
      rw [List.flatMap_cons, List.length_append] at hj
      have ha := hf a
      by_cases hj0 : j < (f a).length
      · -- the component of the head
        have hlen : (f a).length = 1 := by omega
        obtain ⟨x, hxa⟩ := List.length_eq_one_iff.mp hlen
        refine ⟨0, Nat.succ_pos _, x, hxa, ?_⟩
        simp only [List.take_zero, List.flatMap_nil, List.length_nil]
        omega
      · obtain ⟨i, hi, x, hx, hpos⟩ := exists_pos_of_lt hf rest (j := j - (f a).length) (by omega)
        refine ⟨i + 1, Nat.succ_lt_succ hi, x, hx, ?_⟩
        rw [List.take_succ_cons, List.flatMap_cons, List.length_append, hpos]
        omega

/-- Filtering a flatMap of at most singletons filters the leaves. -/
theorem length_filter_flatMap (hf : ∀ a, (f a).length ≤ 1) (q : β → Prop) {_ : DecidablePred q}
    {_ : DecidablePred fun a => ∃ x ∈ f a, q x} :
    ∀ l : List α, ((l.flatMap f).filter q).length =
      (l.filter fun a => ∃ x ∈ f a, q x).length
  | [] => rfl
  | a :: rest => by
      rw [List.flatMap_cons, List.filter_append, List.length_append,
        length_filter_flatMap hf q rest, List.filter_cons]
      have ha := hf a
      split_ifs with hP
      · have hP' : ∃ x ∈ f a, q x := of_decide_eq_true hP
        obtain ⟨x, hx, hqx⟩ := hP'
        have hpos : 0 < ((f a).filter q).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true hqx⟩)
        have hle : ((f a).filter q).length ≤ (f a).length := List.length_filter_le _ _
        rw [List.length_cons]
        omega
      · have hP' : ¬ ∃ x ∈ f a, q x := fun h => hP (decide_eq_true h)
        have hnil : (f a).filter q = [] := List.filter_eq_nil_iff.mpr fun x hx hqx =>
          hP' ⟨x, hx, of_decide_eq_true hqx⟩
        rw [hnil, List.length_nil, Nat.zero_add]

end ListPositions

end Boltzmann.Estimates.Section15QuantitativeTree
