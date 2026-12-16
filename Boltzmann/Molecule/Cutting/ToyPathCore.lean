module

public import Boltzmann.Molecule.Cutting.ToyPathCoreIncidence

/-!
# Original line paths of the alternating matching core

The boundary lines traverse one actual atom; every interior line traverses
the even-index atom followed by its odd-index neighbor. All traversals
retain their original edge lists and complete owner fibers. This file
constructs no second, two-layer raw incidence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathCore

theorem lineOfEdge_index (m : ℕ) (e : (raw m).Edge) :
    ((raw m).lineOfEdge e).val.val = if e.val.val < 2 then 0
      else if e.val.val < 4 then 2 * m + 1 else 1 + (e.val.val - 4) / 3 := by
  dsimp only [raw]
  split_ifs <;> rfl

@[simp] theorem port_line (m : ℕ) (a : Fin (2 * m + 1)) (s : Fin 4) :
    (raw m).lineOfEdge ((raw m).portEdge (port m a s)) =
      line m ⟨a.val + s.val % 2, by have := a.isLt; have := Nat.mod_lt s.val (by omega : 0 < 2); omega⟩ := by
  apply Identity.equivFin.injective
  apply Fin.ext
  change ((raw m).lineOfEdge ((raw m).portEdge (port m a s))).val.val = a.val + s.val % 2
  rw [lineOfEdge_index, port_edge_index]
  have ha := a.isLt
  have hs := s.isLt
  have ha2 := Nat.mod_lt a.val (by omega : 0 < 2)
  have hs2 := Nat.mod_lt s.val (by omega : 0 < 2)
  split_ifs <;> omega

theorem atom_on_left (m : ℕ) (a : Fin (2 * m + 1)) :
    (raw m).AtomOnLine (atom m a) (line m ⟨a.val, by omega⟩) := by
  refine ⟨port m a 0, port_atom m a 0, ?_⟩
  simpa using port_line m a 0

theorem atom_on_right (m : ℕ) (a : Fin (2 * m + 1)) :
    (raw m).AtomOnLine (atom m a) (line m ⟨a.val + 1, by omega⟩) := by
  refine ⟨port m a 1, port_atom m a 1, ?_⟩
  simpa using port_line m a 1

private theorem at_of_side_fiber (m : ℕ) (e : (raw m).Edge) (a : (raw m).Atom)
    (s : Side) (p : (raw m).Port) (hf : (raw m).portsOfEdgeOnSide e s = {p})
    (ha : (raw m).portAtom p = a) : (raw m).EdgeAtAtomOnSide a s e := by
  have hm : p ∈ (raw m).portsOfEdgeOnSide e s := by rw [hf]; simp
  obtain ⟨he, hs⟩ := ((raw m).mem_portsOfEdgeOnSide e s p).mp hm
  exact ((raw m).edgeAtAtomOnSide_iff a s e).mpr ⟨p, ha, hs, he⟩

theorem lower_top_at (m : ℕ) (i : Fin (2 * m)) :
    (raw m).EdgeAtAtomOnSide (lowerAtom m i) .top (interiorEdge m i 1) :=
  at_of_side_fiber m _ _ _ _ (interior_top_fiber m i) (port_atom m _ _)

theorem upper_bottom_at (m : ℕ) (i : Fin (2 * m)) :
    (raw m).EdgeAtAtomOnSide (upperAtom m i) .bottom (interiorEdge m i 1) :=
  at_of_side_fiber m _ _ _ _ (interior_bottom_fiber m i) (port_atom m _ _)

private theorem at_of_fiber (m : ℕ) (e : (raw m).Edge) (a : (raw m).Atom)
    (s : Side) (p : (raw m).Port) (hf : (raw m).portsOfEdge e = {p})
    (ha : (raw m).portAtom p = a) (hs : (raw m).portSide p = s) :
    (raw m).EdgeAtAtomOnSide a s e := by
  have hm : p ∈ (raw m).portsOfEdge e := by rw [hf]; simp
  exact ((raw m).edgeAtAtomOnSide_iff a s e).mpr
    ⟨p, ha, hs, ((raw m).mem_portsOfEdge e p).mp hm⟩

theorem lower_bottom_at (m : ℕ) (i : Fin (2 * m)) :
    (raw m).EdgeAtAtomOnSide (lowerAtom m i) .bottom (interiorEdge m i 0) := by
  apply at_of_fiber m _ _ _ _ (interior_lower_end_fiber m i) (port_atom m _ _)
  rw [port_side, ite_eq_right]
  change ¬ 3 - i.val % 2 < 2
  have := Nat.mod_lt i.val (by omega : 0 < 2)
  omega

theorem upper_top_at (m : ℕ) (i : Fin (2 * m)) :
    (raw m).EdgeAtAtomOnSide (upperAtom m i) .top (interiorEdge m i 2) := by
  apply at_of_fiber m _ _ _ _ (interior_upper_end_fiber m i) (port_atom m _ _)
  rw [port_side, ite_eq_left]
  exact Nat.mod_lt _ (by omega)

theorem boundary_at (m : ℕ) (s : Fin 4) :
    (raw m).EdgeAtAtomOnSide
      (atom m ⟨if s.val < 2 then 0 else 2 * m, by split_ifs <;> omega⟩)
      (if s.val % 2 = 0 then .bottom else .top) (boundaryEdge m s) := by
  apply at_of_fiber m _ _ _ _ (boundary_fiber m s) (port_atom m _ _)
  rw [port_side]
  fin_cases s <;> rfl

theorem lower_serial (m : ℕ) (i : Fin (2 * m)) :
    (raw m).SerialAt (lowerAtom m i) (interiorEdge m i 0) (interiorEdge m i 1) :=
  ⟨lower_bottom_at m i, lower_top_at m i, (interiorEdge_line m i 0).trans (interiorEdge_line m i 1).symm⟩

theorem upper_serial (m : ℕ) (i : Fin (2 * m)) :
    (raw m).SerialAt (upperAtom m i) (interiorEdge m i 1) (interiorEdge m i 2) :=
  ⟨upper_bottom_at m i, upper_top_at m i, (interiorEdge_line m i 1).trans (interiorEdge_line m i 2).symm⟩

theorem interior_parentVia (m : ℕ) (i : Fin (2 * m)) :
    (raw m).ParentVia (interiorEdge m i 1) (upperAtom m i) (lowerAtom m i) :=
  ⟨interiorEdge_form m i 1, upper_bottom_at m i, lower_top_at m i⟩

theorem left_serial (m : ℕ) :
    (raw m).SerialAt (atom m 0) (boundaryEdge m 0) (boundaryEdge m 1) := by
  refine ⟨boundary_at m 0, boundary_at m 1, ?_⟩
  rfl

theorem right_serial (m : ℕ) :
    (raw m).SerialAt (atom m ⟨2 * m, by omega⟩)
      (boundaryEdge m 2) (boundaryEdge m 3) := by
  refine ⟨boundary_at m 2, boundary_at m 3, ?_⟩
  rfl

def leftWalk (m : ℕ) : (raw m).LineTraversal (boundaryEdge m 0)
    (atom m 0) (boundaryEdge m 1) := .finish (left_serial m)

def rightWalk (m : ℕ) : (raw m).LineTraversal (boundaryEdge m 2)
    (atom m ⟨2 * m, by omega⟩) (boundaryEdge m 3) := .finish (right_serial m)

def interiorWalk (m : ℕ) (i : Fin (2 * m)) :
    (raw m).LineTraversal (interiorEdge m i 0) (lowerAtom m i) (interiorEdge m i 2) :=
  .step (lower_serial m i) (interior_parentVia m i) (.finish (upper_serial m i))

@[simp] theorem interiorWalk_edges (m : ℕ) (i : Fin (2 * m)) :
    (interiorWalk m i).edges = [interiorEdge m i 0, interiorEdge m i 1, interiorEdge m i 2] := rfl

@[simp] theorem interiorWalk_atoms (m : ℕ) (i : Fin (2 * m)) :
    (interiorWalk m i).atoms = [lowerAtom m i, upperAtom m i] := rfl

theorem lower_ne_upper (m : ℕ) (i : Fin (2 * m)) : lowerAtom m i ≠ upperAtom m i := by
  intro h
  have he := congrArg (fun a : (raw m).Atom => a.val.val) h
  have hi := Nat.mod_lt i.val (by omega : 0 < 2)
  dsimp [lowerAtom, upperAtom, atom] at he
  omega

theorem leftWalk_coverage (m : ℕ) :
    (leftWalk m).edges.toFinset = (raw m).edgesOfLine (line m 0) := by
  ext e
  rcases e with ⟨⟨e, he⟩⟩
  change e < 6 * m + 4 at he
  simp only [leftWalk, RawIncidence.LineTraversal.edges, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false, RawIncidence.mem_edgesOfLine,
    raw, boundaryEdge, line, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem rightWalk_coverage (m : ℕ) :
    (rightWalk m).edges.toFinset = (raw m).edgesOfLine (line m ⟨2 * m + 1, by omega⟩) := by
  ext e
  rcases e with ⟨⟨e, he⟩⟩
  change e < 6 * m + 4 at he
  simp only [rightWalk, RawIncidence.LineTraversal.edges, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false, RawIncidence.mem_edgesOfLine,
    raw, boundaryEdge, line, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem interiorWalk_coverage (m : ℕ) (i : Fin (2 * m)) :
    (interiorWalk m i).edges.toFinset =
      (raw m).edgesOfLine (line m ⟨i.val + 1, by omega⟩) := by
  change [interiorEdge m i 0, interiorEdge m i 1, interiorEdge m i 2].toFinset = _
  ext e
  rcases e with ⟨⟨e, he⟩⟩
  change e < 6 * m + 4 at he
  have hi := i.isLt
  simp only [List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false, RawIncidence.mem_edgesOfLine,
    raw, interiorEdge, line, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

private theorem endOnSide (m : ℕ) {edge : (raw m).Edge} {a : (raw m).Atom}
    {s : Side} (he : (raw m).edgeForm edge = .nonemptyEnd .free)
    (ha : (raw m).EdgeAtAtomOnSide a s edge) : (raw m).IsEndOnSide s edge := by
  rw [RawIncidence.isEndOnSide_iff]
  obtain ⟨p, _, hs, hp⟩ := ((raw m).edgeAtAtomOnSide_iff a s edge).mp ha
  exact ⟨by rw [RawIncidence.mem_endEdges]; exact .inl he,
    .inr ⟨p, ((raw m).mem_portsOfEdge edge p).mpr hp, hs⟩⟩

private theorem nonempty_of_free (m : ℕ) (edge : (raw m).Edge)
    (hfree : (raw m).edgeForm edge = .nonemptyEnd .free) :
    (raw m).edgeForm edge ≠ .emptyEnd := by
  intro he
  have h := hfree.symm.trans he
  cases h

theorem linePathWellFormed (m : ℕ) : (raw m).LinePathWellFormed := by
  classical
  apply (raw m).linePathWellFormed_of_traversalAlternatives
    (orientation m) (oneArity m) (emptyArity m)
  intro l
  right
  have hl := l.val.isLt
  change l.val.val < 2 * m + 2 at hl
  by_cases hleft : l.val.val = 0
  · have he : l = line m 0 := Identity.equivFin.injective (Fin.ext hleft)
    rw [he]
    refine ⟨_, _, _, leftWalk m, endOnSide m (boundaryEdge_free m 0) (boundary_at m 0),
      endOnSide m (boundaryEdge_free m 1) (boundary_at m 1), nonempty_of_free m _ (boundaryEdge_free m 0),
      nonempty_of_free m _ (boundaryEdge_free m 1), ?_, ?_, leftWalk_coverage m⟩
    · simp [leftWalk, RawIncidence.LineTraversal.edges, boundaryEdge]
    · simp [leftWalk, RawIncidence.LineTraversal.atoms]
  · by_cases hright : l.val.val = 2 * m + 1
    · have he : l = line m ⟨2 * m + 1, by omega⟩ := Identity.equivFin.injective (Fin.ext hright)
      rw [he]
      refine ⟨_, _, _, rightWalk m, endOnSide m (boundaryEdge_free m 2) (boundary_at m 2),
        endOnSide m (boundaryEdge_free m 3) (boundary_at m 3), nonempty_of_free m _ (boundaryEdge_free m 2),
        nonempty_of_free m _ (boundaryEdge_free m 3), ?_, ?_, rightWalk_coverage m⟩
      · simp [rightWalk, RawIncidence.LineTraversal.edges, boundaryEdge]
      · simp [rightWalk, RawIncidence.LineTraversal.atoms]
    · let i : Fin (2 * m) := ⟨l.val.val - 1, by omega⟩
      have he : l = line m ⟨i.val + 1, by omega⟩ := by
        apply Identity.equivFin.injective
        apply Fin.ext
        change l.val.val = i.val + 1
        dsimp [i]
        omega
      rw [he]
      refine ⟨_, _, _, interiorWalk m i, endOnSide m (interiorEdge_form m i 0) (lower_bottom_at m i),
        endOnSide m (interiorEdge_form m i 2) (upper_top_at m i), nonempty_of_free m _ (interiorEdge_form m i 0),
        nonempty_of_free m _ (interiorEdge_form m i 2),
        ?_, ?_, interiorWalk_coverage m i⟩
      · change [interiorEdge m i 0, interiorEdge m i 1, interiorEdge m i 2].Nodup
        simp only [List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, or_false, List.nodup_nil, and_true,
          interiorEdge, Identity.mk.injEq, Fin.mk.injEq]
        omega
      · change [lowerAtom m i, upperAtom m i].Nodup
        simp [lower_ne_upper]

theorem bond_endpoints (m : ℕ) (e : (raw m).BondEdge) :
    ∃ i : Fin (2 * m), e.1 = interiorEdge m i 1 ∧
      (orientation m).parentAtom e = upperAtom m i ∧
      (orientation m).childAtom e = lowerAtom m i := by
  obtain ⟨i, he⟩ := bond_cases m e
  have hv : (raw m).ParentVia e.1 (upperAtom m i) (lowerAtom m i) :=
    he.symm ▸ interior_parentVia m i
  exact ⟨i, he, ((orientation m).eq_parentAtom_of_parentVia hv).symm,
    ((orientation m).eq_childAtom_of_parentVia hv).symm⟩

theorem parent_stages (m : ℕ) {parent child : (raw m).Atom}
    (h : (raw m).Parent parent child) : child.val.val % 2 = 0 ∧ parent.val.val % 2 = 1 := by
  obtain ⟨e, hp, hc⟩ := ((orientation m).parent_iff_exists_bondEdge parent child).mp h
  obtain ⟨i, _, he, hf⟩ := bond_endpoints m e
  rw [hp, hc, he, hf]
  dsimp [lowerAtom, upperAtom, atom]
  have := Nat.mod_lt i.val (by omega : 0 < 2)
  omega

theorem parentAcyclic (m : ℕ) : (raw m).ParentAcyclic := by
  have hchain : ∀ {p c : (raw m).Atom}, Relation.TransGen (raw m).Parent p c →
      c.val.val % 2 < p.val.val % 2 := by
    intro p c h
    induction h with
    | single hp => have hs := parent_stages m hp; omega
    | tail _ hp ih => have hs := parent_stages m hp; omega
  intro a h
  exact Nat.lt_irrefl _ (hchain h)

end Boltzmann.Molecule.ToyPathCore
