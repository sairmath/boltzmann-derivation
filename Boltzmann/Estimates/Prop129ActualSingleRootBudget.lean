module

public import Boltzmann.Estimates.Prop129GraphSingleRootInsertion
public import Boltzmann.Combinatorics.MultigraphIsoComponentSubgraphs

/-!
# Iterate the genuine two-root add-back bound on the actual O-prefix

Transport single-root predicates through literal graph isomorphisms,
including their component circuit ranks. Iterate one-edge insertion, then
apply the actual O-prefix collision-graph isomorphism and its exact deleted
atom count. The resulting bound has the original graph's single roots plus
twice the actual step count. Establishing that the original single set is
empty from Proposition 10.4(9), and reading component cycles as original
Definition 3.19 cycles, remain explicit subsequent obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

variable {Vertex Edge Vertex' Edge' : Type*}
  [Fintype Vertex] [Fintype Edge] [Fintype Vertex'] [Fintype Edge']

/-- Literal graph isomorphisms preserve all three single-root conditions,
with actual marked vertex images and componentwise circuit-rank readers. -/
theorem q129_graph_single_roots_map_iso
    {G : FiniteUndirectedMultigraph Vertex Edge} {H : FiniteUndirectedMultigraph Vertex' Edge'}
    (iso : FiniteUndirectedMultigraphIso G H) (roots initial : Finset Vertex) :
    (q129GraphSingleRoots G roots initial).map iso.vertexEquiv.toEmbedding =
      q129GraphSingleRoots H (roots.map iso.vertexEquiv.toEmbedding) (initial.map iso.vertexEquiv.toEmbedding) := by
  have atVertex (root : Vertex) :
      iso.vertexEquiv root ∈ q129GraphSingleRoots H
        (roots.map iso.vertexEquiv.toEmbedding) (initial.map iso.vertexEquiv.toEmbedding) ↔
      root ∈ q129GraphSingleRoots G roots initial := by
    have rank := iso.componentSubgraph_circuitRank_eq (G.componentOf root)
    rw [iso.componentEquiv_componentOf] at rank
    constructor
    · intro single
      obtain ⟨rooted, only, noInitial, noCycle⟩ := Finset.mem_filter.mp single
      apply Finset.mem_filter.mpr
      refine ⟨by simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using rooted, ?_, ?_, ?_⟩
      · intro other member joined
        apply iso.vertexEquiv.injective
        exact only (iso.vertexEquiv other) (Finset.mem_map.mpr ⟨other, member, rfl⟩)
          ((iso.sameComponent_iff root other).mpr joined)
      · intro linked member joined
        exact noInitial (iso.vertexEquiv linked) (Finset.mem_map.mpr ⟨linked, member, rfl⟩)
          ((iso.sameComponent_iff root linked).mpr joined)
      · rwa [rank]
    · intro single
      obtain ⟨rooted, only, noInitial, noCycle⟩ := Finset.mem_filter.mp single
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_map.mpr ⟨root, rooted, rfl⟩, ?_, ?_, ?_⟩
      · intro other member joined
        obtain ⟨original, oldMember, rfl⟩ := Finset.mem_map.mp member
        exact congrArg iso.vertexEquiv (only original oldMember ((iso.sameComponent_iff root original).mp joined))
      · intro linked member joined
        obtain ⟨original, oldMember, rfl⟩ := Finset.mem_map.mp member
        exact noInitial original oldMember ((iso.sameComponent_iff root original).mp joined)
      · rwa [← rank]
  ext vertex
  obtain ⟨root, rfl⟩ := iso.vertexEquiv.surjective vertex
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  exact (atVertex root).symm

variable [DecidableEq Edge]

private noncomputable def insert_edge_equiv (kept : Finset Edge) (edge : Edge) (fresh : edge ∉ kept) :
    Option {e // e ∈ kept} ≃ {e // e ∈ insert edge kept} := by
  let embedEdge : Option {e // e ∈ kept} → {e // e ∈ insert edge kept}
    | none => ⟨edge, Finset.mem_insert_self _ _⟩
    | some original => ⟨original.val, Finset.mem_insert_of_mem original.property⟩
  apply Equiv.ofBijective embedEdge
  constructor
  · intro first second same
    cases first with
    | none =>
        cases second with
        | none => rfl
        | some second =>
            have value : edge = second.val := congrArg Subtype.val same
            exact False.elim (fresh (value.symm ▸ second.property))
    | some first =>
        cases second with
        | none =>
            have value : first.val = edge := congrArg Subtype.val same
            exact False.elim (fresh (value ▸ first.property))
        | some second =>
            have value : first.val = second.val :=
              congrArg (fun named : {e // e ∈ insert edge kept} => named.val) same
            exact congrArg some (Subtype.ext value)
  · intro current
    rcases Finset.mem_insert.mp current.property with same | old
    · exact ⟨none, Subtype.ext same.symm⟩
    · exact ⟨some ⟨current.val, old⟩, rfl⟩

private theorem single_root_insert_kept_bound (G : FiniteUndirectedMultigraph Vertex Edge)
    (roots initial : Finset Vertex) (kept : Finset Edge) (edge : Edge) (fresh : edge ∉ kept) :
    (q129GraphSingleRoots (G.edgeSubgraph kept) roots initial).card ≤
      (q129GraphSingleRoots (G.edgeSubgraph (insert edge kept)) roots initial).card + 2 := by
  obtain ⟨⟨first, second⟩, endpoints⟩ := Sym2.mk_surjective (G.endpoints edge)
  let iso : FiniteUndirectedMultigraphIso ((G.edgeSubgraph kept).insertEdge first second)
      (G.edgeSubgraph (insert edge kept)) := {
    vertexEquiv := Equiv.refl _
    edgeEquiv := insert_edge_equiv kept edge fresh
    endpoints_map := by
      intro original
      cases original with
      | none =>
          change G.endpoints edge = Sym2.map (Equiv.refl _) (Sym2.mk first second)
          simpa using endpoints.symm
      | some original =>
          change G.endpoints original.val = Sym2.map (Equiv.refl _) (G.endpoints original.val)
          simp }
  have count := congrArg Finset.card (q129_graph_single_roots_map_iso iso roots initial)
  have rootsMap : roots.map iso.vertexEquiv.toEmbedding = roots := by simp [iso]
  have initialMap : initial.map iso.vertexEquiv.toEmbedding = initial := by simp [iso]
  rw [Finset.card_map, rootsMap, initialMap] at count
  have bound := q129_graph_single_root_insert_bound (G.edgeSubgraph kept) roots initial first second
  rwa [count] at bound

/-- Add back any concrete finite set of original edge identities, paying
at most two single roots per insertion. Existing edges are not charged. -/
theorem q129_graph_single_roots_added_edges_bound (G : FiniteUndirectedMultigraph Vertex Edge)
    (roots initial : Finset Vertex) (kept added : Finset Edge) :
    (q129GraphSingleRoots (G.edgeSubgraph kept) roots initial).card ≤
      (q129GraphSingleRoots (G.edgeSubgraph (kept ∪ added)) roots initial).card + 2 * added.card := by
  induction added using Finset.induction_on with
  | empty =>
      rw [Finset.union_empty, Finset.card_empty, Nat.mul_zero, Nat.add_zero]
  | @insert edge added fresh ih =>
      rw [Finset.union_insert, Finset.card_insert_of_notMem fresh]
      by_cases old : edge ∈ kept ∪ added
      · rw [Finset.insert_eq_of_mem old]
        omega
      · have step := single_root_insert_kept_bound G roots initial (kept ∪ added) edge old
        omega

/-- Removing an actual finite edge set creates at most twice its size
in additional single roots. No original single-set vanishing is assumed. -/
theorem q129_graph_single_roots_removed_edges_bound (G : FiniteUndirectedMultigraph Vertex Edge)
    (roots initial : Finset Vertex) (region removed : Finset Edge) :
    (q129GraphSingleRoots (G.edgeSubgraph (region \ removed)) roots initial).card ≤
      (q129GraphSingleRoots (G.edgeSubgraph region) roots initial).card + 2 * removed.card := by
  have bound := q129_graph_single_roots_added_edges_bound G roots initial (region \ removed) (region ∩ removed)
  have restored : (region \ removed) ∪ (region ∩ removed) = region := by
    ext edge
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [restored] at bound
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (Finset.card_le_card (Finset.inter_subset_right (s₁ := region) (s₂ := removed)))) _)

/-- The actual O-prefix obeys the two-per-step single-root budget on any
original atom region, with both markings transported by its SAME line map.
This keeps the original graph's single-root term explicit. -/
theorem q129_actual_prefix_single_roots_bound {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (region : Finset source.incidence.Atom)
    (roots initial : Finset source.incidence.Line) :
    (q129GraphSingleRoots
      ((target.incidence.lineCollisionGraph trace.target_wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
        (Finset.univ.filter fun atom => trace.retainedAtomEmbedding atom ∈ region))
      (roots.map trace.lineEquiv.toEmbedding) (initial.map trace.lineEquiv.toEmbedding)).card ≤
      (q129GraphSingleRoots
        ((source.incidence.lineCollisionGraph trace.source_wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph region)
        roots initial).card + 2 * trace.stepCount := by
  let iso := (q129ActualPrefixLineGraphIso trace region).symm
  have count := congrArg Finset.card (q129_graph_single_roots_map_iso iso roots initial)
  rw [Finset.card_map] at count
  have vertex : iso.vertexEquiv = trace.lineEquiv := rfl
  rw [vertex] at count
  change (q129GraphSingleRoots
    ((source.incidence.lineCollisionGraph trace.source_wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
      (region \ q1217ActualPrefixDeletedAtoms trace)) roots initial).card = _ at count
  rw [← count]
  have bound := q129_graph_single_roots_removed_edges_bound
    (source.incidence.lineCollisionGraph trace.source_wellFormed.atomsHaveTwoBottomPorts) roots initial
    region (q1217ActualPrefixDeletedAtoms trace)
  rw [q1217_actual_prefix_deleted_card] at bound
  exact bound

end Boltzmann.HardSphere
