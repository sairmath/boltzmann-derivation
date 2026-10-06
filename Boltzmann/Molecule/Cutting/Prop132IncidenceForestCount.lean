module

public import Boltzmann.Molecule.Cutting.Prop132CrowdedSegmentLabels

/-!
# Proposition 13.2: the auxiliary forest's literal incidence count

Two distinct segment incidences per atom inject two copies of the atom
set into the edges of the bipartite incidence forest. A finite forest has
at most as many edges as vertices, hence there are at most as many such
atoms as segment labels. The source application embeds restricted atoms
and labels into the proved original lower atom--segment forest.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

private theorem forest_edges_le_vertices {V : Type*} [Fintype V]
    (G : SimpleGraph V) (forest : G.IsAcyclic) :
    Nat.card G.edgeSet ≤ Fintype.card V := by
  classical
  by_cases inhabited : Nonempty V
  · letI := inhabited
    obtain ⟨H, inside, _upper, tree⟩ :=
      (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top forest
    have bound : G.edgeFinset.card ≤ H.edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr inside)
    have count := tree.card_edgeFinset
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    omega
  · haveI : IsEmpty V := not_nonempty_iff.mp inhabited
    have empty : G.edgeFinset = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro edge _
      obtain ⟨a, b⟩ := edge
      exact isEmptyElim a
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, empty, Finset.card_empty]
    exact Nat.zero_le _

/-- Any finite incidence forest with two distinct neighbours for each atom
has at least as many segment labels as atoms. No exact-degree or matching
certificate is needed. -/
theorem p132_incidence_two_neighbors_card_le
    {V I : Type*} [Fintype V] [Fintype I] (support : I → Set V)
    (forest : (proposition1218IncidenceGraph support).IsAcyclic)
    (two : ∀ a : V, ∃ i j : I, i ≠ j ∧ a ∈ support i ∧ a ∈ support j) :
    Fintype.card V ≤ Fintype.card I := by
  classical
  choose first second different firstMem secondMem using two
  let graph := proposition1218IncidenceGraph support
  let neighbor (a : V) (b : Bool) : I := if b then first a else second a
  have adjacent (a : V) (b : Bool) : graph.Adj (.inl a) (.inr (neighbor a b)) := by
    cases b
    · exact secondMem a
    · exact firstMem a
  let edge (p : V × Bool) : graph.edgeSet :=
    ⟨s(Sum.inl p.1, Sum.inr (neighbor p.1 p.2)), adjacent p.1 p.2⟩
  have injective : Function.Injective edge := by
    rintro ⟨a, b⟩ ⟨c, d⟩ equal
    have endpoints := Sym2.eq_iff.mp (congrArg Subtype.val equal)
    rcases endpoints with ⟨left, right⟩ | ⟨impossible, _⟩
    · have ac : a = c := Sum.inl.inj left
      subst c
      have same : neighbor a b = neighbor a d := Sum.inr.inj right
      have bd : b = d := by
        cases b <;> cases d
        · rfl
        · exact False.elim (different a same.symm)
        · exact False.elim (different a same)
        · rfl
      subst d
      rfl
    · cases impossible
  have lower := Fintype.card_le_of_injective edge injective
  have upper := forest_edges_le_vertices graph forest
  rw [Nat.card_eq_fintype_card] at upper
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum] at lower upper
  omega

end Boltzmann.Combinatorics

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The auxiliary-graph edge bound from the actual lower forest. Each atom
supplies its two distinct original labels in the displayed finite family;
all incidences retain their original segment support. -/
theorem p132_lower_two_segment_card_le
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (atoms : Finset M.Atom) (inside : atoms ⊆ U.lower)
    (labels : Finset M.MaximalOvSegment)
    (two : ∀ a : M.AtomIn atoms, ∃ i ∈ labels, ∃ j ∈ labels, i ≠ j ∧
      ⟨a.1, inside a.2⟩ ∈ M.proposition1218BoundarySegmentSupport U i ∧
      ⟨a.1, inside a.2⟩ ∈ M.proposition1218BoundarySegmentSupport U j) :
    atoms.card ≤ labels.card := by
  classical
  let support (i : ↥labels) : Set (M.AtomIn atoms) :=
    {a | (⟨a.1, inside a.2⟩ : M.AtomIn U.lower) ∈ M.proposition1218BoundarySegmentSupport U i.1}
  let graph := Boltzmann.Combinatorics.proposition1218IncidenceGraph support
  let map : graph →g M.proposition1218BoundaryIncidenceGraph U := {
    toFun := fun x => match x with
      | .inl a => .inl ⟨a.1, inside a.2⟩
      | .inr i => .inr i.1
    map_rel' := by
      intro x y adjacent
      cases x <;> cases y <;> exact adjacent }
  have injective : Function.Injective map := by
    intro x y equal
    cases x with
    | inl a =>
        cases y with
        | inl b =>
            have same : (⟨a.1, inside a.2⟩ : M.AtomIn U.lower) = ⟨b.1, inside b.2⟩ :=
              Sum.inl.inj equal
            have values : a.1 = b.1 := congrArg (fun x : M.AtomIn U.lower => x.1) same
            exact congrArg Sum.inl (Subtype.ext values)
        | inr i =>
            change (Sum.inl (⟨a.1, inside a.2⟩ : M.AtomIn U.lower) :
              M.AtomIn U.lower ⊕ M.MaximalOvSegment) = Sum.inr i.1 at equal
            cases equal
    | inr i =>
        cases y with
        | inl a =>
            change (Sum.inr i.1 : M.AtomIn U.lower ⊕ M.MaximalOvSegment) =
              Sum.inl (⟨a.1, inside a.2⟩ : M.AtomIn U.lower) at equal
            cases equal
        | inr j => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj equal))
  have acyclic := (p1218_boundary_incidenceGraph_isAcyclic path noTwo hbond forest noReverse).comap map injective
  have neighbors (a : M.AtomIn atoms) : ∃ i j : ↥labels, i ≠ j ∧ a ∈ support i ∧ a ∈ support j := by
    obtain ⟨i, hi, j, hj, different, first, second⟩ := two a
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, fun equal => different (congrArg Subtype.val equal), first, second⟩
  have bound := Boltzmann.Combinatorics.p132_incidence_two_neighbors_card_le support acyclic neighbors
  simpa only [Fintype.card_coe] using bound

end Boltzmann.Molecule.RawIncidence
