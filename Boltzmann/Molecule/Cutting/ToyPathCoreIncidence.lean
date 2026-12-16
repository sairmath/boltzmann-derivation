module

public import Boltzmann.Molecule.Cutting.ToyBasic
public import Boltzmann.Molecule.LinePathFromTraversalAlternatives

/-!
# One layer of alternating neighboring-particle collisions

There are `2*m+2` original particle ranks and `2*m+1` C-atoms.
Atom `a` joins ranks `a` and `a+1`. Even atom indices form the first
matching and odd indices the second. Boundary ranks have two original
edges; interior ranks have three. All names below are actual finite
identities. No two-layer incidence or cutting operation is redefined.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathCore

private def edgeIndex (m a s : ℕ) : ℕ :=
  if a = 0 ∧ s % 2 = 0 then (if s < 2 then 1 else 0)
  else if a = 2 * m ∧ s % 2 = 1 then (if s < 2 then 3 else 2)
  else 4 + 3 * (a + s % 2 - 1) + a % 2 + (if s < 2 then 1 else 0)

private theorem edgeIndex_lt (m a s : ℕ) (ha : a < 2 * m + 1) (_hs : s < 4) :
    edgeIndex m a s < 6 * m + 4 := by
  have ha2 := Nat.mod_lt a (by omega : 0 < 2)
  have hs2 := Nat.mod_lt s (by omega : 0 < 2)
  unfold edgeIndex
  split_ifs <;> omega

abbrev raw (m : ℕ) : RawIncidence where
  atomCount := 2 * m + 1
  edgeCount := 6 * m + 4
  portCount := 4 * (2 * m + 1)
  lineCount := 2 * m + 2
  linkCount := 0
  atomKind := fun _ => .C
  edgeForm := fun e => if 4 ≤ e.val.val ∧ (e.val.val - 4) % 3 = 1
    then .bond else .nonemptyEnd .free
  portAtom := fun p => ⟨⟨p.val.val / 4, by have := p.val.isLt; omega⟩⟩
  portSide := fun p => if p.val.val % 4 < 2 then .top else .bottom
  portEdge := fun p => ⟨⟨edgeIndex m (p.val.val / 4) (p.val.val % 4),
    edgeIndex_lt m _ _ (by have := p.val.isLt; omega) (Nat.mod_lt _ (by omega))⟩⟩
  lineOfEdge := fun e => if e.val.val < 2 then ⟨⟨0, by omega⟩⟩
    else if e.val.val < 4 then ⟨⟨2 * m + 1, by omega⟩⟩
    else ⟨⟨1 + (e.val.val - 4) / 3, by have := e.val.isLt; omega⟩⟩

def atom (m : ℕ) (a : Fin (2 * m + 1)) : (raw m).Atom := ⟨a⟩

def line (m : ℕ) (p : Fin (2 * m + 2)) : (raw m).Line := ⟨p⟩

def port (m : ℕ) (a : Fin (2 * m + 1)) (s : Fin 4) : (raw m).Port :=
  ⟨⟨4 * a.val + s.val, by have := a.isLt; have := s.isLt; dsimp [raw]; omega⟩⟩

def boundaryEdge (m : ℕ) (s : Fin 4) : (raw m).Edge :=
  ⟨⟨s.val, by have := s.isLt; dsimp [raw]; omega⟩⟩

def interiorEdge (m : ℕ) (i : Fin (2 * m)) (k : Fin 3) : (raw m).Edge :=
  ⟨⟨4 + 3 * i.val + k.val, by have := i.isLt; have := k.isLt; dsimp [raw]; omega⟩⟩

def lowerAtom (m : ℕ) (i : Fin (2 * m)) : (raw m).Atom :=
  atom m ⟨i.val + i.val % 2, by have := i.isLt; have := Nat.mod_lt i.val (by omega : 0 < 2); omega⟩

def upperAtom (m : ℕ) (i : Fin (2 * m)) : (raw m).Atom :=
  atom m ⟨i.val + 1 - i.val % 2, by have := i.isLt; omega⟩

@[simp] theorem port_atom (m : ℕ) (a : Fin (2 * m + 1)) (s : Fin 4) :
    (raw m).portAtom (port m a s) = atom m a := by
  apply Identity.equivFin.injective
  apply Fin.ext
  have := s.isLt
  change (4 * a.val + s.val) / 4 = a.val
  omega

@[simp] theorem port_side (m : ℕ) (a : Fin (2 * m + 1)) (s : Fin 4) :
    (raw m).portSide (port m a s) = if s.val < 2 then .top else .bottom := by
  have := s.isLt
  have hmod : (4 * a.val + s.val) % 4 = s.val := by omega
  change (if (4 * a.val + s.val) % 4 < 2 then Side.top else .bottom) = _
  rw [hmod]

@[simp] theorem port_edge_index (m : ℕ) (a : Fin (2 * m + 1)) (s : Fin 4) :
    ((raw m).portEdge (port m a s)).val.val =
      if a.val = 0 ∧ s.val % 2 = 0 then (if s.val < 2 then 1 else 0)
      else if a.val = 2 * m ∧ s.val % 2 = 1 then (if s.val < 2 then 3 else 2)
      else 4 + 3 * (a.val + s.val % 2 - 1) + a.val % 2 + (if s.val < 2 then 1 else 0) := by
  have hs := s.isLt
  have hdiv : (4 * a.val + s.val) / 4 = a.val := by omega
  have hmod : (4 * a.val + s.val) % 4 = s.val := by omega
  simp only [raw, port, hdiv, hmod, edgeIndex]

@[simp] theorem boundaryEdge_free (m : ℕ) (s : Fin 4) :
    (raw m).edgeForm (boundaryEdge m s) = .nonemptyEnd .free := by
  have := s.isLt
  simp only [raw, boundaryEdge]
  rw [ite_eq_right (by omega)]

@[simp] theorem interiorEdge_form (m : ℕ) (i : Fin (2 * m)) (k : Fin 3) :
    (raw m).edgeForm (interiorEdge m i k) =
      if k.val = 1 then .bond else .nonemptyEnd .free := by
  have hk := k.isLt
  have hsub : 4 + 3 * i.val + k.val - 4 = 3 * i.val + k.val := by omega
  have hmod : (3 * i.val + k.val) % 3 = k.val := by omega
  simp only [raw, interiorEdge, hsub, hmod, show 4 ≤ 4 + 3 * i.val + k.val by omega, true_and]

@[simp] theorem interiorEdge_line (m : ℕ) (i : Fin (2 * m)) (k : Fin 3) :
    (raw m).lineOfEdge (interiorEdge m i k) = line m ⟨i.val + 1, by omega⟩ := by
  apply Identity.equivFin.injective
  apply Fin.ext
  have hk := k.isLt
  simp only [raw, interiorEdge, line,
    ite_eq_right (show ¬ 4 + 3 * i.val + k.val < 2 by omega),
    ite_eq_right (show ¬ 4 + 3 * i.val + k.val < 4 by omega)]
  change 1 + (4 + 3 * i.val + k.val - 4) / 3 = i.val + 1
  omega

@[simp] theorem boundaryEdge_line (m : ℕ) (s : Fin 4) :
    ((raw m).lineOfEdge (boundaryEdge m s)).val.val =
      if s.val < 2 then 0 else 2 * m + 1 := by
  have := s.isLt
  simp only [raw, boundaryEdge]
  split_ifs <;> rfl

theorem full (m : ℕ) : (raw m).IsFull := by
  apply (raw m).isFull_iff_no_fixedEnd.mpr
  intro edge
  change (if _ then EdgeForm.bond else .nonemptyEnd .free) ≠ .nonemptyEnd .fixed
  split_ifs <;> simp

theorem cmolecule (m : ℕ) : (raw m).IsCMolecule := fun _ => rfl

theorem bond_iff (m : ℕ) (edge : (raw m).Edge) :
    (raw m).edgeForm edge = .bond ↔ 4 ≤ edge.val.val ∧ (edge.val.val - 4) % 3 = 1 := by
  change (if _ then EdgeForm.bond else .nonemptyEnd .free) = .bond ↔ _
  split_ifs <;> simp_all

theorem edge_cases (m : ℕ) (edge : (raw m).Edge) :
    (∃ s : Fin 4, edge = boundaryEdge m s) ∨
      ∃ (i : Fin (2 * m)) (k : Fin 3), edge = interiorEdge m i k := by
  have he := edge.val.isLt
  change edge.val.val < 6 * m + 4 at he
  by_cases h : edge.val.val < 4
  · exact .inl ⟨⟨edge.val.val, h⟩, rfl⟩
  · right
    refine ⟨⟨(edge.val.val - 4) / 3, by omega⟩,
      ⟨(edge.val.val - 4) % 3, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Identity.equivFin.injective
    apply Fin.ext
    change edge.val.val = 4 + 3 * ((edge.val.val - 4) / 3) + (edge.val.val - 4) % 3
    omega

theorem bond_cases (m : ℕ) (edge : (raw m).BondEdge) :
    ∃ i : Fin (2 * m), edge.1 = interiorEdge m i 1 := by
  have h := (bond_iff m edge.1).mp edge.2
  have he := edge.1.val.isLt
  change edge.1.val.val < 6 * m + 4 at he
  refine ⟨⟨(edge.1.val.val - 4) / 3, by omega⟩, ?_⟩
  apply Identity.equivFin.injective
  apply Fin.ext
  change edge.1.val.val = 4 + 3 * ((edge.1.val.val - 4) / 3) + 1
  omega

theorem top_fiber (m : ℕ) (a : Fin (2 * m + 1)) :
    (raw m).topPortsAt (atom m a) = {port m a 0, port m a 1} := by
  ext p
  rcases a with ⟨a, ha⟩
  rcases p with ⟨⟨p, hp⟩⟩
  simp only [RawIncidence.topPortsAt, RawIncidence.portsAtAtomOnSide,
    Finset.mem_filter, RawIncidence.mem_portFinset, true_and, Finset.mem_insert,
    Finset.mem_singleton, raw, atom, port, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem bottom_fiber (m : ℕ) (a : Fin (2 * m + 1)) :
    (raw m).bottomPortsAt (atom m a) = {port m a 2, port m a 3} := by
  ext p
  rcases a with ⟨a, ha⟩
  rcases p with ⟨⟨p, hp⟩⟩
  simp only [RawIncidence.bottomPortsAt, RawIncidence.portsAtAtomOnSide,
    Finset.mem_filter, RawIncidence.mem_portFinset, true_and, Finset.mem_insert,
    Finset.mem_singleton, raw, atom, port, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem twoTop (m : ℕ) : (raw m).AtomsHaveTwoTopPorts := by
  intro a
  rw [show a = atom m a.val from rfl, top_fiber, Finset.card_pair_eq_two_iff]
  intro h
  have := congrArg (fun p : (raw m).Port => p.val.val) h
  dsimp [port] at this
  omega

theorem twoBottom (m : ℕ) : (raw m).AtomsHaveTwoBottomPorts := by
  intro a
  rw [show a = atom m a.val from rfl, bottom_fiber, Finset.card_pair_eq_two_iff]
  intro h
  have := congrArg (fun p : (raw m).Port => p.val.val) h
  dsimp [port] at this
  omega

theorem interior_top_fiber (m : ℕ) (i : Fin (2 * m)) :
    (raw m).portsOfEdgeOnSide (interiorEdge m i 1) .top =
      {port m (lowerAtom m i).val ⟨1 - i.val % 2, by omega⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  have hi := i.isLt
  have hi2 := Nat.mod_lt i.val (by omega : 0 < 2)
  simp only [RawIncidence.mem_portsOfEdgeOnSide, Finset.mem_singleton,
    raw, interiorEdge, port, lowerAtom, atom, edgeIndex, Identity.mk.injEq, Fin.mk.injEq]
  rcases Nat.mod_two_eq_zero_or_one i.val with hpar | hpar <;>
    simp only [hpar] <;> split_ifs <;> simp_all <;> omega

theorem interior_bottom_fiber (m : ℕ) (i : Fin (2 * m)) :
    (raw m).portsOfEdgeOnSide (interiorEdge m i 1) .bottom =
      {port m (upperAtom m i).val ⟨2 + i.val % 2, by have := Nat.mod_lt i.val (by omega : 0 < 2); omega⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  have hi := i.isLt
  have hi2 := Nat.mod_lt i.val (by omega : 0 < 2)
  simp only [RawIncidence.mem_portsOfEdgeOnSide, Finset.mem_singleton,
    raw, interiorEdge, port, upperAtom, atom, edgeIndex, Identity.mk.injEq, Fin.mk.injEq]
  rcases Nat.mod_two_eq_zero_or_one i.val with hpar | hpar <;>
    simp only [hpar] <;> split_ifs <;> simp_all <;> omega

theorem boundary_fiber (m : ℕ) (s : Fin 4) :
    (raw m).portsOfEdge (boundaryEdge m s) =
      {port m ⟨if s.val < 2 then 0 else 2 * m, by split_ifs <;> omega⟩
        ⟨if s.val < 2 then 2 - 2 * s.val else 7 - 2 * s.val, by have := s.isLt; split_ifs <;> omega⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  have hs := s.isLt
  simp only [RawIncidence.mem_portsOfEdge, Finset.mem_singleton,
    raw, boundaryEdge, port, edgeIndex, Identity.mk.injEq, Fin.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem interior_lower_end_fiber (m : ℕ) (i : Fin (2 * m)) :
    (raw m).portsOfEdge (interiorEdge m i 0) =
      {port m (lowerAtom m i).val ⟨3 - i.val % 2, by have := Nat.mod_lt i.val (by omega : 0 < 2); omega⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  have hi := i.isLt
  have hi2 := Nat.mod_lt i.val (by omega : 0 < 2)
  simp only [RawIncidence.mem_portsOfEdge, Finset.mem_singleton,
    raw, interiorEdge, port, lowerAtom, atom, edgeIndex, Identity.mk.injEq, Fin.mk.injEq]
  rcases Nat.mod_two_eq_zero_or_one i.val with hpar | hpar <;>
    simp only [hpar] <;> split_ifs <;> simp_all <;> omega

theorem interior_upper_end_fiber (m : ℕ) (i : Fin (2 * m)) :
    (raw m).portsOfEdge (interiorEdge m i 2) =
      {port m (upperAtom m i).val ⟨i.val % 2, by have := Nat.mod_lt i.val (by omega : 0 < 2); omega⟩} := by
  ext p
  rcases p with ⟨⟨p, hp⟩⟩
  have hi := i.isLt
  have hi2 := Nat.mod_lt i.val (by omega : 0 < 2)
  simp only [RawIncidence.mem_portsOfEdge, Finset.mem_singleton,
    raw, interiorEdge, port, upperAtom, atom, edgeIndex, Identity.mk.injEq, Fin.mk.injEq]
  rcases Nat.mod_two_eq_zero_or_one i.val with hpar | hpar <;>
    simp only [hpar] <;> split_ifs <;> simp_all <;> omega

theorem orientation (m : ℕ) : (raw m).BondOrientationWellFormed := by
  have hf (e : (raw m).Edge) (he : (raw m).edgeForm e = .bond) :
      ((raw m).portsOfEdgeOnSide e .bottom).card = 1 ∧
        ((raw m).portsOfEdgeOnSide e .top).card = 1 := by
    obtain ⟨i, hi⟩ := bond_cases m ⟨e, he⟩
    change e = interiorEdge m i 1 at hi
    rw [hi, interior_bottom_fiber, interior_top_fiber]
    simp
  exact ⟨fun e he => (hf e he).1, fun e he => (hf e he).2⟩

theorem oneArity (m : ℕ) : (raw m).NonemptyEndsHaveOnePort := by
  intro edge status hform
  rcases edge_cases m edge with ⟨s, rfl⟩ | ⟨i, k, rfl⟩
  · rw [boundary_fiber]
    exact Finset.card_singleton _
  · have hk := k.isLt
    rw [interiorEdge_form] at hform
    have hne : k.val ≠ 1 := by intro he; rw [ite_eq_left he] at hform; cases hform
    have he : k = 0 ∨ k = 2 := by
      have hv : k.val = 0 ∨ k.val = 2 := by omega
      exact hv.imp Fin.ext Fin.ext
    rcases he with rfl | rfl
    · rw [interior_lower_end_fiber]
      exact Finset.card_singleton _
    · rw [interior_upper_end_fiber]
      exact Finset.card_singleton _

theorem emptyArity (m : ℕ) : (raw m).EmptyEndsHaveNoPorts := by
  intro edge hform
  change (if _ then EdgeForm.bond else .nonemptyEnd .free) = .emptyEnd at hform
  split_ifs at hform

end Boltzmann.Molecule.ToyPathCore
