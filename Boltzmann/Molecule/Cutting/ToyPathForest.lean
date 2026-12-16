module

public import Boltzmann.Molecule.Cutting.ToyPathCore
public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.Molecule.DeletedClusters
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The original alternating core is a path

The path coordinate is the original atom index. Its edge at coordinate `i`
is exactly `interiorEdge m i 1`, with the two actual endpoints `i` and `i+1`.
Both the simple graph and the literal bond multigraph are forests. Every
original line and edge belongs to this connected core, including the two
boundary lines.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathCore

noncomputable section

theorem bondAdjacent_iff_consecutive (m : ℕ) (a b : (raw m).Atom) :
    (raw m).BondAdjacent a b ↔
      a.val.val + 1 = b.val.val ∨ b.val.val + 1 = a.val.val := by
  have forward {a b : (raw m).Atom} (hp : (raw m).Parent a b) :
      a.val.val + 1 = b.val.val ∨ b.val.val + 1 = a.val.val := by
    obtain ⟨e, ha, hb⟩ := ((orientation m).parent_iff_exists_bondEdge a b).mp hp
    obtain ⟨i, _, he, hf⟩ := bond_endpoints m e
    rw [ha, hb, he, hf]
    dsimp [upperAtom, lowerAtom, atom]
    have := Nat.mod_lt i.val (by omega : 0 < 2)
    omega
  have backward {a b : (raw m).Atom} (hab : a.val.val + 1 = b.val.val) :
      (raw m).BondAdjacent a b := by
    have hb := b.val.isLt
    let i : Fin (2 * m) := ⟨a.val.val, by change b.val.val < 2 * m + 1 at hb; omega⟩
    have hp : (raw m).Parent (upperAtom m i) (lowerAtom m i) :=
      ⟨_, interior_parentVia m i⟩
    have hi := Nat.mod_lt i.val (by omega : 0 < 2)
    have heq (x y : (raw m).Atom) (h : x.val.val = y.val.val) : x = y :=
      Identity.equivFin.injective (Fin.ext h)
    by_cases hpar : i.val % 2 = 0
    · have hl : lowerAtom m i = a := by apply heq; dsimp [lowerAtom, atom, i]; dsimp [i] at hpar; omega
      have hu : upperAtom m i = b := by apply heq; dsimp [upperAtom, atom, i]; dsimp [i] at hpar; omega
      exact Or.inr (hu ▸ hl ▸ hp)
    · have hl : lowerAtom m i = b := by apply heq; dsimp [lowerAtom, atom, i]; dsimp [i] at hpar hi; omega
      have hu : upperAtom m i = a := by apply heq; dsimp [upperAtom, atom, i]; dsimp [i] at hpar hi; omega
      exact Or.inl (hu ▸ hl ▸ hp)
  exact ⟨fun h => h.elim forward (fun h => (forward h).symm),
    fun h => h.elim backward (fun h => ((raw m).bondAdjacent_symm (backward h)))⟩

/-- This graph isomorphism reads the original atom index; its inverse wraps
that same index as an original atom in the full carrier. -/
def bondPathIso (m : ℕ) :
    (raw m).bondSimpleGraph Finset.univ ≃g SimpleGraph.pathGraph (2 * m + 1) where
  toFun a := a.1.val
  invFun a := ⟨atom m a, Finset.mem_univ _⟩
  left_inv a := by cases a with | mk a ha => cases a; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.pathGraph_adj, RawIncidence.bondSimpleGraph_adj,
      bondAdjacent_iff_consecutive]
    constructor
    · intro h
      refine ⟨?_, h⟩
      intro he
      have hv := congrArg (fun x : (raw m).AtomIn Finset.univ => x.1.val.val) he
      change a.1.val.val + 1 = b.1.val.val ∨ b.1.val.val + 1 = a.1.val.val at h
      omega
    · exact And.right

private theorem pathGraph_acyclic (n : ℕ) : (SimpleGraph.pathGraph n).IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  have bridge {a b : Fin n} (hab : a.val + 1 = b.val) :
      (SimpleGraph.pathGraph n).IsBridge s(a, b) := by
    rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_iff_reflTransGen]
    intro hreach
    have stays {x y : Fin n}
        (hxy : ((SimpleGraph.pathGraph n).deleteEdges {s(a, b)}).Adj x y)
        (hx : x.val ≤ a.val) : y.val ≤ a.val := by
      obtain ⟨hxy, hne⟩ := SimpleGraph.deleteEdges_adj.mp hxy
      rw [SimpleGraph.pathGraph_adj] at hxy
      by_contra hy
      have hxa : x = a := Fin.ext (by omega)
      have hyb : y = b := Fin.ext (by omega)
      subst x; subst y
      exact hne (Set.mem_singleton _)
    have bound : ∀ {c : Fin n},
        Relation.ReflTransGen ((SimpleGraph.pathGraph n).deleteEdges {s(a, b)}).Adj a c →
        c.val ≤ a.val := by
      intro c hc
      induction hc with
      | refl => exact le_rfl
      | tail _ hadj ih => exact stays hadj ih
    have hb := bound hreach
    omega
  intro a b hab
  rcases SimpleGraph.pathGraph_adj.mp hab with h | h
  · exact bridge h
  · simpa only [Sym2.eq_swap] using bridge h

/-- The original atom bond graph is a connected, acyclic path. -/
theorem bond_tree (m : ℕ) : ((raw m).bondSimpleGraph Finset.univ).IsTree :=
  (bondPathIso m).isTree_iff.mpr
    ⟨SimpleGraph.connected_pathGraph_add_one (2 * m), pathGraph_acyclic _⟩

/-- The literal bond multigraph is a forest, retaining the original edge
identity at each consecutive pair of atoms. -/
theorem bond_forest (m : ℕ) :
    ((raw m).inducedBondMultigraph (orientation m) Finset.univ).IsForest := by
  classical
  let index (e : (raw m).BondEdge) : Fin (2 * m) := (bond_endpoints m e).choose
  have spec (e : (raw m).BondEdge) := (bond_endpoints m e).choose_spec
  let vertex (k : Fin (2 * m + 1)) : (raw m).AtomIn Finset.univ :=
    ⟨atom m k, Finset.mem_univ _⟩
  apply ((raw m).inducedBondMultigraph (orientation m) Finset.univ).isForest_of_rankedCertificate
  refine {
    rank := fun a => a.1.val.val
    edgeParent := fun e => vertex ⟨(index e.1).val, by have := (index e.1).isLt; omega⟩
    edgeChild := fun e => vertex ⟨(index e.1).val + 1, by have := (index e.1).isLt; omega⟩
    connects := ?_
    rank_decreases := fun _ => Nat.lt_succ_self _
    edgeChild_injective := ?_ }
  · intro e
    apply ((raw m).inducedBondMultigraph_connects_iff (orientation m) Finset.univ e _ _).mpr
    have hp := (spec e.1).2.1
    have hc := (spec e.1).2.2
    change (orientation m).parentAtom e.1 = upperAtom m (index e.1) at hp
    change (orientation m).childAtom e.1 = lowerAtom m (index e.1) at hc
    dsimp only [RawIncidence.BondConnectsWithin]
    rw [hp, hc]
    have hi := Nat.mod_lt (index e.1).val (by omega : 0 < 2)
    by_cases hpar : (index e.1).val % 2 = 0
    · right
      constructor <;> apply Identity.equivFin.injective <;> apply Fin.ext <;>
        dsimp [upperAtom, lowerAtom, atom, vertex, Identity.equivFin] <;> omega
    · left
      constructor <;> apply Identity.equivFin.injective <;> apply Fin.ext <;>
        dsimp [upperAtom, lowerAtom, atom, vertex, Identity.equivFin] <;> omega
  · intro e f heq
    have hv := congrArg (fun a : (raw m).AtomIn Finset.univ => a.1.val.val) heq
    have hi : index e.1 = index f.1 := Fin.ext (by dsimp [vertex, atom] at hv; omega)
    apply Subtype.ext
    apply Subtype.ext
    exact (spec e.1).1.trans ((congrArg (fun i => interiorEdge m i 1) hi).trans (spec f.1).1.symm)

/-- Every original line has an actual incident atom, also when `m = 0`. -/
theorem line_intersects (m : ℕ) (l : (raw m).Line) :
    (raw m).LineIntersectsAtomSet Finset.univ l := by
  have hl := l.val.isLt
  change l.val.val < 2 * m + 2 at hl
  by_cases h : l.val.val < 2 * m + 1
  · refine ⟨atom m ⟨l.val.val, h⟩, Finset.mem_univ _, ?_⟩
    convert atom_on_left m ⟨l.val.val, h⟩ using 1
    cases l
    rfl
  · have he : l = line m ⟨2 * m + 1, by omega⟩ :=
      Identity.equivFin.injective (Fin.ext (by change l.val.val = 2 * m + 1; omega))
    exact ⟨atom m ⟨2 * m, by omega⟩, Finset.mem_univ _, he.symm ▸ atom_on_right m ⟨2 * m, by omega⟩⟩

/-- Every pair of original particle lines meets this same atom path. -/
theorem lines_connected (m : ℕ) (first second : (raw m).Line) :
    (raw m).LinesConnectedVia Finset.univ first second := by
  obtain ⟨a, ha, hal⟩ := line_intersects m first
  obtain ⟨b, hb, hbl⟩ := line_intersects m second
  exact ⟨a, b, ha, hb, hal, hbl,
    ((raw m).bondSimpleGraph_reachable_iff Finset.univ _ _).mp
      ((bond_tree m).connected ⟨a, ha⟩ ⟨b, hb⟩)⟩

/-- Every original edge has an actual atom endpoint. This includes all free
ends and is proved from the explicit original edge cases. -/
theorem edge_incident (m : ℕ) (e : (raw m).Edge) :
    ∃ (a : (raw m).Atom) (s : Side), (raw m).EdgeAtAtomOnSide a s e := by
  rcases edge_cases m e with ⟨s, rfl⟩ | ⟨i, k, rfl⟩
  · exact ⟨_, _, boundary_at m s⟩
  · fin_cases k
    · exact ⟨_, _, lower_bottom_at m i⟩
    · exact ⟨_, _, lower_top_at m i⟩
    · exact ⟨_, _, upper_top_at m i⟩

/-- All original edges have the same edge-based complete-component owner;
the proof joins actual incident ports along the original atom path. -/
theorem edges_same_component (m : ℕ) (first second : (raw m).Edge) :
    (raw m).SameMoleculeComponent first second := by
  let chosen (a : (raw m).Atom) := (raw m).portEdge (port m a.val 0)
  have chosen_at (a : (raw m).Atom) :
      (raw m).EdgeAtAtomOnSide a .top (chosen a) := by
    apply ((raw m).edgeAtAtomOnSide_iff a .top _).mpr
    refine ⟨port m a.val 0, ?_, port_side m a.val 0, rfl⟩
    cases a
    exact port_atom m _ _
  have incident_connected {a : (raw m).Atom} {e f : (raw m).Edge} {s t : Side}
      (he : (raw m).EdgeAtAtomOnSide a s e)
      (hf : (raw m).EdgeAtAtomOnSide a t f) :
      (raw m).SameMoleculeComponent e f := Relation.EqvGen.rel _ _ ⟨a, s, t, he, hf⟩
  have adjacent {a b : (raw m).Atom} (hab : (raw m).BondAdjacent a b) :
      (raw m).SameMoleculeComponent (chosen a) (chosen b) := by
    have forward {a b : (raw m).Atom} (h : (raw m).Parent a b) :
        (raw m).SameMoleculeComponent (chosen a) (chosen b) := by
      obtain ⟨e, _, he, hf⟩ := h
      exact Relation.EqvGen.trans _ _ _ (incident_connected (chosen_at a) he)
        (incident_connected hf (chosen_at b))
    exact hab.elim forward (fun h => Relation.EqvGen.symm _ _ (forward h))
  have chosen_connected (a b : (raw m).AtomIn Finset.univ) :
      (raw m).SameMoleculeComponent (chosen a.1) (chosen b.1) := by
    have hs := ((raw m).bondSimpleGraph_reachable_iff Finset.univ a b).mp
      ((bond_tree m).connected a b)
    induction hs with
    | rel _ _ h => exact adjacent h
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  obtain ⟨a, sa, ha⟩ := edge_incident m first
  obtain ⟨b, sb, hb⟩ := edge_incident m second
  exact Relation.EqvGen.trans _ _ _ (incident_connected ha (chosen_at a))
    (Relation.EqvGen.trans _ _ _
      (chosen_connected ⟨a, Finset.mem_univ _⟩ ⟨b, Finset.mem_univ _⟩)
      (incident_connected (chosen_at b) hb))

end
end Boltzmann.Molecule.ToyPathCore
