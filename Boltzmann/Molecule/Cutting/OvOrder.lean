module

public import Boltzmann.Molecule.Cutting.AtomPorts

/-!
# Ov-adjacency refines the parent order

Definition 8.4(1) says an ov-parent of an atom is an ancestor of it "along this
ov-segment".  The bonds of an ov-segment are ordinary bonds of the molecule, so
an ov-parent is in particular an ancestor in the strict order of Definition
3.5(2).  Definition 12.1(3) needs exactly this: the highest remaining atom of
`Sn` has no remaining ov-parent inside `Sn`, and every ov-child of an atom of
`Sn` is again in `Sn`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- An edge incident on both sides at two atoms is a bond joining them. -/
theorem parentVia_of_edgeAtAtomOnSide (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} {x y : M.Atom}
    (hx : M.EdgeAtAtomOnSide x .bottom e) (hy : M.EdgeAtAtomOnSide y .top e) :
    M.ParentVia e x y := by
  classical
  obtain ⟨p, hpatom, hpside, hpedge⟩ := M.exists_port_of_edgeAtAtomOnSide hx
  obtain ⟨q, hqatom, hqside, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hy
  have hpq : p ≠ q := by
    intro hEq
    rw [hEq, hqside] at hpside
    exact Side.noConfusion hpside
  have hsub : ({p, q} : Finset M.Port) ⊆ M.portsOfEdge e := by
    intro x hx'
    rcases Finset.mem_insert.mp hx' with rfl | hx''
    · exact (M.mem_portsOfEdge e x).mpr hpedge
    · rw [Finset.mem_singleton] at hx''
      exact hx'' ▸ (M.mem_portsOfEdge e q).mpr hqedge
  have hcard : 2 ≤ (M.portsOfEdge e).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hpq] at this
  have hbond : M.edgeForm e = .bond := by
    cases hform : M.edgeForm e with
    | bond => rfl
    | nonemptyEnd status =>
        exact absurd (hpath.nonemptyEndArity e status hform) (by omega)
    | emptyEnd =>
        exact absurd (M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity
          hform) (by
            intro hEq
            rw [hEq] at hcard
            simp at hcard)
  exact ⟨hbond, hx, hy⟩

/-- The atoms joined by a serial chain are comparable in the strict order of
Definition 3.5(2). -/
theorem precedes_of_chain (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {child : M.Atom} {lower : M.Edge}
    (hlow : M.EdgeAtAtomOnSide child .top lower) :
    ∀ {upper : M.Edge}, Relation.ReflTransGen M.OSerialNext lower upper →
      ∀ {parent : M.Atom}, M.EdgeAtAtomOnSide parent .bottom upper →
        M.Precedes child parent := by
  intro upper hchain
  induction hchain with
  | refl =>
      intro parent hup
      exact Relation.TransGen.single
        ⟨lower, M.parentVia_of_edgeAtAtomOnSide hpath hup hlow⟩
  | @tail mid top _ hstep ih =>
      intro parent hup
      obtain ⟨o, _, hs⟩ := hstep
      exact Relation.TransGen.head
        ⟨top, M.parentVia_of_edgeAtAtomOnSide hpath hup hs.2.1⟩ (ih hs.1)

/-- **Definition 8.4(1).**  An ov-parent is an ancestor. -/
theorem precedes_of_ovParent (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {parent child : M.Atom} (h : M.OvParent parent child) :
    M.Precedes child parent := by
  obtain ⟨upper, lower, hup, hlow, hchain⟩ := h
  exact M.precedes_of_chain hpath hlow hchain hup

/-- A surviving strict descendant of an atom of a descendant set is again in
that set, and is never its anchor. -/
theorem mem_descendantsIn_of_precedes (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) {S : Finset M.Atom} {n m a : M.Atom}
    (hm : m ∈ M.descendantsIn S n) (hprec : M.Precedes a m) (ha : a ∈ S) :
    a ∈ M.descendantsIn S n ∧ a ≠ n := by
  classical
  rw [mem_descendantsIn] at hm
  have han : M.Precedes a n := by
    rcases hm.2 with hEq | hmn
    · exact hEq ▸ hprec
    · exact Relation.TransGen.trans hmn hprec
  refine ⟨(M.mem_descendantsIn S n a).mpr ⟨ha, Or.inr han⟩, ?_⟩
  intro hEq
  subst hEq
  exact hacyclic a han

/-- An ov-child is a descendant, so it belongs to every descendant set that
contains its ov-parent, and it is never the anchor of that set. -/
theorem mem_descendantsIn_of_ovParent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {S : Finset M.Atom} {n m a : M.Atom}
    (hm : m ∈ M.descendantsIn S n) (h : M.OvParent m a) (ha : a ∈ S) :
    a ∈ M.descendantsIn S n ∧ a ≠ n := by
  classical
  rw [mem_descendantsIn] at hm
  have ham : M.Precedes a m := M.precedes_of_ovParent hpath h
  have han : M.Precedes a n := by
    rcases hm.2 with hEq | hmn
    · exact hEq ▸ ham
    · exact Relation.TransGen.trans hmn ham
  refine ⟨(M.mem_descendantsIn S n a).mpr ⟨ha, Or.inr han⟩, ?_⟩
  intro hEq
  subst hEq
  exact hacyclic a han

end RawIncidence

end Boltzmann.Molecule
