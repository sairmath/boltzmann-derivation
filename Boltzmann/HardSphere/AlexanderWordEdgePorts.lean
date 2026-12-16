module

public import Boltzmann.HardSphere.AlexanderWordAtomPorts

/-!
# Exact bond and end ports of the collision-word incidence

The explicit adjacent-visit gap carrier gives one port on each side of an
internal bond, one port at a nonempty end, and none at a vacant particle's
empty end. No edge or atom arity certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical

namespace Boltzmann.HardSphere.AlexanderWordIncidence

open Boltzmann.Molecule

variable {N : ℕ} (word : List (AlexanderBackwardPair N))

/-- A bond is exactly a strictly internal local visit gap. -/
theorem edgeForm_bond_iff (edge : Edge word) :
    edgeForm word edge = .bond ↔
      0 < edge.2.val ∧ edge.2.val < (visits word edge.1).card := by
  constructor
  · intro form
    by_cases empty : (visits word edge.1).card = 0
    · simp [edgeForm, empty] at form
    by_cases first : edge.2.val = 0
    · simp [edgeForm, empty, first] at form
    by_cases last : edge.2.val = (visits word edge.1).card
    · simp [edgeForm, empty, last] at form
    exact ⟨Nat.pos_of_ne_zero first, by have bound := edge.2.isLt; omega⟩
  · rintro ⟨positive, before⟩
    have nonzero : (visits word edge.1).card ≠ 0 := ne_of_gt (positive.trans before)
    have internal : ¬ (edge.2.val = 0 ∨ edge.2.val = (visits word edge.1).card) :=
      fun endpoint => endpoint.elim (ne_of_gt positive) (ne_of_lt before)
    simp only [edgeForm, ite_eq_right nonzero, ite_eq_right internal]

/-- Empty edges are precisely the distinct zero-visit particle slots. -/
theorem edgeForm_empty_iff (edge : Edge word) :
    edgeForm word edge = .emptyEnd ↔ (visits word edge.1).card = 0 := by
  unfold edgeForm
  split_ifs <;> simp_all

/-- A nonempty end is free and at exactly one exterior slot of a particle
with a nonempty visit carrier. -/
theorem edgeForm_nonempty_iff (edge : Edge word) (status : EndStatus) :
    edgeForm word edge = .nonemptyEnd status ↔
      (visits word edge.1).card ≠ 0 ∧
        (edge.2.val = 0 ∨ edge.2.val = (visits word edge.1).card) ∧ status = .free := by
  unfold edgeForm
  split_ifs <;> cases status <;> simp_all

/-- An actual edge and temporal side uniquely determine their port. -/
theorem port_ext_of_edge_side {p q : Port word}
    (edge : portEdge word p = portEdge word q) (side : portSide word p = portSide word q) :
    p = q := by
  rcases p with ⟨i, k, s⟩
  rcases q with ⟨j, l, t⟩
  have owner : i = j := congrArg (fun e : Edge word => e.1) edge
  subst j
  have bits : s = t := by cases s <;> cases t <;> simp_all [portSide]
  subst t
  have slots := congrArg (fun e : Edge word => e.2.val) edge
  have indices : k = l := by
    apply Fin.ext
    cases s <;> simpa [portEdge] using slots
  subst l
  rfl

/-- Every represented edge-side fiber has precisely its one actual port. -/
theorem portsOfEdgeOnSide_card_of_port (p : Port word) :
    ((incidence word).portsOfEdgeOnSide (edgeNaming word (portEdge word p))
      (portSide word p)).card = 1 := by
  apply Finset.card_eq_one_iff_existsUnique.mpr
  refine ⟨portNaming word p, by simp, ?_⟩
  intro named member
  obtain ⟨q, rfl⟩ := (portNaming word).surjective named
  simp at member
  exact congrArg (portNaming word) (port_ext_of_edge_side word member.1 member.2)

/-- Both temporal ports of every actual internal gap are constructed. -/
theorem bondOrientation : (incidence word).BondOrientationWellFormed := by
  constructor
  · intro named form
    obtain ⟨⟨i, k⟩, rfl⟩ := (edgeNaming word).surjective named
    rw [edgeForm_named] at form
    have internal := (edgeForm_bond_iff word ⟨i, k⟩).mp form
    change 0 < k.val ∧ k.val < (visits word i).card at internal
    let p : Port word := ⟨i, ⟨k.val, internal.2⟩, false⟩
    have adjacent : portEdge word p = ⟨i, k⟩ := rfl
    have card := portsOfEdgeOnSide_card_of_port word p
    change ((incidence word).portsOfEdgeOnSide (edgeNaming word (portEdge word p)) .bottom).card = 1 at card
    rwa [adjacent] at card
  · intro named form
    obtain ⟨⟨i, k⟩, rfl⟩ := (edgeNaming word).surjective named
    rw [edgeForm_named] at form
    have internal := (edgeForm_bond_iff word ⟨i, k⟩).mp form
    change 0 < k.val ∧ k.val < (visits word i).card at internal
    let p : Port word := ⟨i, ⟨k.val - 1, by omega⟩, true⟩
    have adjacent : portEdge word p = ⟨i, k⟩ := by
      dsimp [portEdge, p]
      apply congrArg (fun slot : Fin ((visits word i).card + 1) => (⟨i, slot⟩ : Edge word))
      apply Fin.ext
      change k.val - 1 + 1 = k.val
      omega
    have card := portsOfEdgeOnSide_card_of_port word p
    change ((incidence word).portsOfEdgeOnSide (edgeNaming word (portEdge word p)) .top).card = 1 at card
    rwa [adjacent] at card

/-- Each internal gap has exactly two distinct temporal incidences. -/
theorem bondsHaveTwoPorts : (incidence word).BondsHaveTwoPorts :=
  (bondOrientation word).bondsHaveTwoPorts

private theorem port_unique_at_boundary {p q : Port word}
    (boundary : (portEdge word p).2.val = 0 ∨
      (portEdge word p).2.val = (visits word p.1).card)
    (edge : portEdge word p = portEdge word q) : p = q := by
  rcases p with ⟨i, k, s⟩
  rcases q with ⟨j, l, t⟩
  have owner : i = j := congrArg (fun e : Edge word => e.1) edge
  subst j
  have slots := congrArg (fun e : Edge word => e.2.val) edge
  have hk := k.isLt
  have hl := l.isLt
  cases s <;> cases t
  all_goals
    simp [portEdge] at slots boundary
    have indices : k = l := Fin.ext (by omega)
    subst l
    first | rfl | omega

/-- Every exterior nonempty gap has exactly one actual port. The proof
constructs it at the first/last visit, including a one-collision line. -/
theorem nonemptyEndsHaveOnePort : (incidence word).NonemptyEndsHaveOnePort := by
  intro named status form
  obtain ⟨⟨i, k⟩, rfl⟩ := (edgeNaming word).surjective named
  rw [edgeForm_named] at form
  obtain ⟨nonzero, boundary, _free⟩ := (edgeForm_nonempty_iff word ⟨i, k⟩ status).mp form
  have positive : 0 < (visits word i).card := Nat.pos_of_ne_zero nonzero
  have existsPort : ∃ p : Port word, portEdge word p = ⟨i, k⟩ := by
    rcases boundary with first | last
    · change k.val = 0 at first
      refine ⟨⟨i, ⟨0, positive⟩, false⟩, ?_⟩
      dsimp [portEdge]
      apply congrArg (fun slot : Fin ((visits word i).card + 1) => (⟨i, slot⟩ : Edge word))
      apply Fin.ext
      exact first.symm
    · change k.val = (visits word i).card at last
      refine ⟨⟨i, ⟨(visits word i).card - 1, by omega⟩, true⟩, ?_⟩
      dsimp [portEdge]
      apply congrArg (fun slot : Fin ((visits word i).card + 1) => (⟨i, slot⟩ : Edge word))
      apply Fin.ext
      change (visits word i).card - 1 + 1 = k.val
      omega
  obtain ⟨p, adjacent⟩ := existsPort
  have boundaryP : (portEdge word p).2.val = 0 ∨
      (portEdge word p).2.val = (visits word p.1).card := by
    have owner : p.1 = i := congrArg (fun e : Edge word => e.1) adjacent
    rw [adjacent, owner]
    exact boundary
  apply Finset.card_eq_one_iff_existsUnique.mpr
  refine ⟨portNaming word p, by simp [adjacent], ?_⟩
  intro named member
  obtain ⟨q, rfl⟩ := (portNaming word).surjective named
  have edge : portEdge word q = ⟨i, k⟩ := by simpa using member
  exact congrArg (portNaming word)
    (port_unique_at_boundary word boundaryP (adjacent.trans edge.symm)).symm

/-- A particle with no visit has no incidence on its own empty edge. -/
theorem emptyEndsHaveNoPorts : (incidence word).EmptyEndsHaveNoPorts := by
  intro named form
  obtain ⟨⟨i, k⟩, rfl⟩ := (edgeNaming word).surjective named
  rw [edgeForm_named] at form
  have empty := (edgeForm_empty_iff word ⟨i, k⟩).mp form
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro named member
  obtain ⟨p, rfl⟩ := (portNaming word).surjective named
  have edge : portEdge word p = ⟨i, k⟩ := by simpa using member
  have owner : p.1 = i := congrArg (fun e : Edge word => e.1) edge
  have bound := p.2.1.isLt
  have zero : (visits word p.1).card = 0 :=
    (congrArg (fun j => (visits word j).card) owner).trans empty
  exact (Nat.not_lt_zero _) (lt_of_lt_of_eq bound zero)

/-- All existing raw arity fields are constructed from the actual word
carriers. No source molecule or any of its well-formedness laws is a premise. -/
theorem arityWellFormed : (incidence word).ArityWellFormed :=
  ⟨bondsHaveTwoPorts word, nonemptyEndsHaveOnePort word, emptyEndsHaveNoPorts word,
    atomsHaveTwoTopPorts word, atomsHaveTwoBottomPorts word⟩

end Boltzmann.HardSphere.AlexanderWordIncidence
