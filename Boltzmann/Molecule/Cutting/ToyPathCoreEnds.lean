module

public import Boltzmann.Molecule.Cutting.ToyPathCore
public import Boltzmann.Molecule.Cutting.CutEffect

/-!
# Original first and last ends of the path core

The existing particle-line end selectors name the literal boundary edges
or the first and third original interior edges. Their unique incident
atoms are read through the original ports. For `m ≥ 1` the ordered pair
of these actual incident atoms distinguishes the original particle lines.
This is a local source incidence theorem, not a two-layer NoTwo theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathCore

private theorem free_end_on_side (m : ℕ) {e : (raw m).Edge}
    {a : (raw m).Atom} {side : Side}
    (he : (raw m).edgeForm e = .nonemptyEnd .free)
    (ha : (raw m).EdgeAtAtomOnSide a side e) :
    (raw m).IsEndOnSide side e := by
  obtain ⟨p, _, hs, hp⟩ := ((raw m).edgeAtAtomOnSide_iff a side e).mp ha
  exact ((raw m).isEndOnSide_iff side e).mpr
    ⟨by rw [RawIncidence.mem_endEdges]; exact .inl he,
      .inr ⟨p, ((raw m).mem_portsOfEdge e p).mpr hp, hs⟩⟩

private theorem bottom_selector (m : ℕ) {l : (raw m).Line}
    {e : (raw m).Edge} {a : (raw m).Atom}
    (he : (raw m).edgeForm e = .nonemptyEnd .free)
    (ha : (raw m).EdgeAtAtomOnSide a .bottom e)
    (hl : (raw m).lineOfEdge e = l) :
    ((linePathWellFormed m).lineEnds.bottomEndOf l).1 = e := by
  have hb : (raw m).IsBottomEnd e := free_end_on_side m he ha
  have h := congrArg Subtype.val
    ((linePathWellFormed m).lineEnds.bottomEndOf_lineOfEdge ⟨e, hb⟩)
  change ((linePathWellFormed m).lineEnds.bottomEndOf ((raw m).lineOfEdge e)).1 = e at h
  rwa [hl] at h

private theorem top_selector (m : ℕ) {l : (raw m).Line}
    {e : (raw m).Edge} {a : (raw m).Atom}
    (he : (raw m).edgeForm e = .nonemptyEnd .free)
    (ha : (raw m).EdgeAtAtomOnSide a .top e)
    (hl : (raw m).lineOfEdge e = l) :
    ((linePathWellFormed m).lineEnds.topEndOf l).1 = e := by
  have ht : (raw m).IsTopEnd e := free_end_on_side m he ha
  have h := congrArg Subtype.val
    ((linePathWellFormed m).lineEnds.topEndOf_lineOfEdge ⟨e, ht⟩)
  change ((linePathWellFormed m).lineEnds.topEndOf ((raw m).lineOfEdge e)).1 = e at h
  rwa [hl] at h

@[simp] theorem bottomEndOf_left (m : ℕ) :
    ((linePathWellFormed m).lineEnds.bottomEndOf (line m 0)).1 = boundaryEdge m 0 :=
  bottom_selector m (boundaryEdge_free m 0) (boundary_at m 0) rfl

@[simp] theorem topEndOf_left (m : ℕ) :
    ((linePathWellFormed m).lineEnds.topEndOf (line m 0)).1 = boundaryEdge m 1 :=
  top_selector m (boundaryEdge_free m 1) (boundary_at m 1) rfl

@[simp] theorem bottomEndOf_right (m : ℕ) :
    ((linePathWellFormed m).lineEnds.bottomEndOf
      (line m ⟨2 * m + 1, by omega⟩)).1 = boundaryEdge m 2 :=
  bottom_selector m (boundaryEdge_free m 2) (boundary_at m 2) rfl

@[simp] theorem topEndOf_right (m : ℕ) :
    ((linePathWellFormed m).lineEnds.topEndOf
      (line m ⟨2 * m + 1, by omega⟩)).1 = boundaryEdge m 3 :=
  top_selector m (boundaryEdge_free m 3) (boundary_at m 3) rfl

@[simp] theorem bottomEndOf_interior (m : ℕ) (i : Fin (2 * m)) :
    ((linePathWellFormed m).lineEnds.bottomEndOf
      (line m ⟨i.val + 1, by omega⟩)).1 = interiorEdge m i 0 :=
  bottom_selector m (interiorEdge_form m i 0) (lower_bottom_at m i) (interiorEdge_line m i 0)

@[simp] theorem topEndOf_interior (m : ℕ) (i : Fin (2 * m)) :
    ((linePathWellFormed m).lineEnds.topEndOf
      (line m ⟨i.val + 1, by omega⟩)).1 = interiorEdge m i 2 :=
  top_selector m (interiorEdge_form m i 2) (upper_top_at m i) (interiorEdge_line m i 2)

private theorem free_incidence_iff (m : ℕ) {e : (raw m).Edge}
    {a b : (raw m).Atom} {side : Side}
    (he : (raw m).edgeForm e = .nonemptyEnd .free)
    (ha : (raw m).EdgeAtAtomOnSide a side e) :
    (raw m).EdgeAtAtomOnSide b side e ↔ b = a := by
  obtain ⟨p, hpa, _hps, hpe⟩ := ((raw m).edgeAtAtomOnSide_iff a side e).mp ha
  constructor
  · intro hb
    exact ((raw m).eq_of_edgeAtAtomOnSide_nonemptyEnd
      (linePathWellFormed m) he hpe hb).1.trans hpa
  · rintro rfl
    exact ha

theorem bottomEndOf_left_at_iff (m : ℕ) (a : (raw m).Atom) :
    (raw m).EdgeAtAtomOnSide a .bottom
      ((linePathWellFormed m).lineEnds.bottomEndOf (line m 0)).1 ↔ a = atom m 0 := by
  rw [bottomEndOf_left]
  exact free_incidence_iff m (boundaryEdge_free m 0) (boundary_at m 0)

theorem topEndOf_left_at_iff (m : ℕ) (a : (raw m).Atom) :
    (raw m).EdgeAtAtomOnSide a .top
      ((linePathWellFormed m).lineEnds.topEndOf (line m 0)).1 ↔ a = atom m 0 := by
  rw [topEndOf_left]
  exact free_incidence_iff m (boundaryEdge_free m 1) (boundary_at m 1)

theorem bottomEndOf_right_at_iff (m : ℕ) (a : (raw m).Atom) :
    (raw m).EdgeAtAtomOnSide a .bottom
      ((linePathWellFormed m).lineEnds.bottomEndOf
        (line m ⟨2 * m + 1, by omega⟩)).1 ↔ a = atom m ⟨2 * m, by omega⟩ := by
  rw [bottomEndOf_right]
  exact free_incidence_iff m (boundaryEdge_free m 2) (boundary_at m 2)

theorem topEndOf_right_at_iff (m : ℕ) (a : (raw m).Atom) :
    (raw m).EdgeAtAtomOnSide a .top
      ((linePathWellFormed m).lineEnds.topEndOf
        (line m ⟨2 * m + 1, by omega⟩)).1 ↔ a = atom m ⟨2 * m, by omega⟩ := by
  rw [topEndOf_right]
  exact free_incidence_iff m (boundaryEdge_free m 3) (boundary_at m 3)

theorem bottomEndOf_interior_at_iff (m : ℕ) (i : Fin (2 * m)) (a : (raw m).Atom) :
    (raw m).EdgeAtAtomOnSide a .bottom
      ((linePathWellFormed m).lineEnds.bottomEndOf
        (line m ⟨i.val + 1, by omega⟩)).1 ↔ a = lowerAtom m i := by
  rw [bottomEndOf_interior]
  exact free_incidence_iff m (interiorEdge_form m i 0) (lower_bottom_at m i)

theorem topEndOf_interior_at_iff (m : ℕ) (i : Fin (2 * m)) (a : (raw m).Atom) :
    (raw m).EdgeAtAtomOnSide a .top
      ((linePathWellFormed m).lineEnds.topEndOf
        (line m ⟨i.val + 1, by omega⟩)).1 ↔ a = upperAtom m i := by
  rw [topEndOf_interior]
  exact free_incidence_iff m (interiorEdge_form m i 2) (upper_top_at m i)

private theorem end_atoms_cases (m : ℕ) (l : (raw m).Line)
    {a b : (raw m).Atom}
    (ha : (raw m).EdgeAtAtomOnSide a .bottom
      ((linePathWellFormed m).lineEnds.bottomEndOf l).1)
    (hb : (raw m).EdgeAtAtomOnSide b .top
      ((linePathWellFormed m).lineEnds.topEndOf l).1) :
    (l = line m 0 ∧ a = atom m 0 ∧ b = atom m 0) ∨
    (l = line m ⟨2 * m + 1, by omega⟩ ∧
      a = atom m ⟨2 * m, by omega⟩ ∧ b = atom m ⟨2 * m, by omega⟩) ∨
    ∃ i : Fin (2 * m), l = line m ⟨i.val + 1, by omega⟩ ∧
      a = lowerAtom m i ∧ b = upperAtom m i := by
  have hl := l.val.isLt
  change l.val.val < 2 * m + 2 at hl
  by_cases hleft : l.val.val = 0
  · have he : l = line m 0 := Identity.equivFin.injective (Fin.ext hleft)
    subst l
    exact .inl ⟨rfl, (bottomEndOf_left_at_iff m a).mp ha,
      (topEndOf_left_at_iff m b).mp hb⟩
  by_cases hright : l.val.val = 2 * m + 1
  · have he : l = line m ⟨2 * m + 1, by omega⟩ :=
      Identity.equivFin.injective (Fin.ext hright)
    rw [he] at ha hb
    exact .inr (.inl ⟨he, (bottomEndOf_right_at_iff m a).mp ha,
      (topEndOf_right_at_iff m b).mp hb⟩)
  · let i : Fin (2 * m) := ⟨l.val.val - 1, by omega⟩
    have he : l = line m ⟨i.val + 1, by omega⟩ := by
      apply Identity.equivFin.injective
      apply Fin.ext
      change l.val.val = i.val + 1
      dsimp [i]
      omega
    rw [he] at ha hb
    exact .inr (.inr ⟨i, he, (bottomEndOf_interior_at_iff m i a).mp ha,
      (topEndOf_interior_at_iff m i b).mp hb⟩)

/-- Two original lines with the same actual first and last incident atoms
are equal. `m ≥ 1` excludes the single-atom core, where its two boundary
lines really share that ordered atom pair. -/
theorem line_eq_of_end_atoms (m : ℕ) (hm : 1 ≤ m)
    {first second : (raw m).Line} {a b : (raw m).Atom}
    (hfirstBottom : (raw m).EdgeAtAtomOnSide a .bottom
      ((linePathWellFormed m).lineEnds.bottomEndOf first).1)
    (hfirstTop : (raw m).EdgeAtAtomOnSide b .top
      ((linePathWellFormed m).lineEnds.topEndOf first).1)
    (hsecondBottom : (raw m).EdgeAtAtomOnSide a .bottom
      ((linePathWellFormed m).lineEnds.bottomEndOf second).1)
    (hsecondTop : (raw m).EdgeAtAtomOnSide b .top
      ((linePathWellFormed m).lineEnds.topEndOf second).1) : first = second := by
  rcases end_atoms_cases m first hfirstBottom hfirstTop with
    ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨i, rfl, ha, hb⟩ <;>
    rcases end_atoms_cases m second hsecondBottom hsecondTop with
      ⟨rfl, h'a, h'b⟩ | ⟨rfl, h'a, h'b⟩ | ⟨j, rfl, h'a, h'b⟩
  · rfl
  · have he := congrArg (fun x : (raw m).Atom => x.val.val) (ha.symm.trans h'a)
    change 0 = 2 * m at he
    omega
  · exact False.elim ((lower_ne_upper m j) (h'a.symm.trans (ha.trans (hb.symm.trans h'b))))
  · have he := congrArg (fun x : (raw m).Atom => x.val.val) (ha.symm.trans h'a)
    change 2 * m = 0 at he
    omega
  · rfl
  · exact False.elim ((lower_ne_upper m j) (h'a.symm.trans (ha.trans (hb.symm.trans h'b))))
  · exact False.elim ((lower_ne_upper m i) (ha.symm.trans (h'a.trans (h'b.symm.trans hb))))
  · exact False.elim ((lower_ne_upper m i) (ha.symm.trans (h'a.trans (h'b.symm.trans hb))))
  · have he := congrArg (fun x : (raw m).Atom => x.val.val) (ha.symm.trans h'a)
    have he' := congrArg (fun x : (raw m).Atom => x.val.val) (hb.symm.trans h'b)
    change i.val + i.val % 2 = j.val + j.val % 2 at he
    change i.val + 1 - i.val % 2 = j.val + 1 - j.val % 2 at he'
    have hi := Nat.mod_lt i.val (by omega : 0 < 2)
    have hj := Nat.mod_lt j.val (by omega : 0 < 2)
    have hij : i = j := Fin.ext (by omega)
    subst j
    rfl

end Boltzmann.Molecule.ToyPathCore
