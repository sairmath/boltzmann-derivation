module

public import Boltzmann.Combinatorics.FiniteMultigraphInsertEdge
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Exact component updates in a collision history

The vertices are particle identities and the edges are collision identities,
not distinct particle pairs. Inserting another collision between the same
particles therefore inserts another edge. This is the combinatorial step in
the initial lemma and part (5) of the supplied `Alexander.tex`.

All component carriers are computed from graph connectivity. No update law,
component-size bound, or circuit-rank identity is a structure field. The
particle-count reading is the one in Proposition 4.5(5); no equality with the
different literal atom-count reading of equation (4.2) is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open FiniteUndirectedMultigraph

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- The actual particles connected to a chosen particle in a collision graph. -/
def alexanderClusterParticles (G : FiniteUndirectedMultigraph V E) (p : V) : Finset V := by
  classical
  exact Finset.univ.filter fun q => G.componentOf q = G.componentOf p

/-- Actual collision identities in the chosen component, with repetitions of
an unordered pair retained as different identities. -/
def alexanderClusterCollisions (G : FiniteUndirectedMultigraph V E) (p : V) : Finset E := by
  classical
  exact Finset.univ.filter fun e => G.edgeComponent e = G.componentOf p

/-- Integral Euler excess of the particle/collision component. -/
def alexanderClusterExcess (G : FiniteUndirectedMultigraph V E) (p : V) : ℤ :=
  (alexanderClusterCollisions G p).card - (alexanderClusterParticles G p).card + 1

/-- The displayed Euler excess is the circuit rank of the actual induced
component graph, not an independently supplied collision counter. -/
theorem alexanderClusterExcess_eq_circuitRank (G : FiniteUndirectedMultigraph V E) (p : V) :
    alexanderClusterExcess G p = (G.componentSubgraph (G.componentOf p)).circuitRank := by
  classical
  unfold alexanderClusterExcess circuitRank
  rw [G.card_component_componentSubgraph]
  congr 2
  · congr 1
    simp only [alexanderClusterCollisions, Fintype.card_subtype,
      G.edgeInComponent_iff]
  · congr 1
    simp only [alexanderClusterParticles, Fintype.card_subtype]

/-- Nonnegativity follows from the graph theorem, including isolated particles. -/
theorem alexanderClusterExcess_nonneg (G : FiniteUndirectedMultigraph V E) (p : V) :
    0 ≤ alexanderClusterExcess G p := by
  rw [alexanderClusterExcess_eq_circuitRank]
  exact (G.componentSubgraph (G.componentOf p)).circuitRank_nonneg

private theorem insert_component_first (G : FiniteUndirectedMultigraph V E) (a b x : V) :
    (G.insertEdge a b).componentOf x = (G.insertEdge a b).componentOf a ↔
      G.componentOf x = G.componentOf a ∨ G.componentOf x = G.componentOf b := by
  change G.componentMapInsertEdge a b (G.componentOf x) =
    G.componentMapInsertEdge a b (G.componentOf a) ↔ _
  rw [G.componentMapInsertEdge_eq_iff]
  aesop

private theorem insert_component_other (G : FiniteUndirectedMultigraph V E)
    (a b p x : V) (ha : G.componentOf p ≠ G.componentOf a)
    (hb : G.componentOf p ≠ G.componentOf b) :
    (G.insertEdge a b).componentOf x = (G.insertEdge a b).componentOf p ↔
      G.componentOf x = G.componentOf p := by
  change G.componentMapInsertEdge a b (G.componentOf x) =
    G.componentMapInsertEdge a b (G.componentOf p) ↔ _
  rw [G.componentMapInsertEdge_eq_iff]
  aesop

private theorem insert_edgeComponent_some (G : FiniteUndirectedMultigraph V E)
    (a b : V) (e : E) :
    (G.insertEdge a b).edgeComponent (some e) =
      (G.insertEdge a b).componentOf (G.edgeVertex e) := by
  exact (G.insertEdge a b).componentOf_eq_of_mem_endpoints
    ((G.insertEdge a b).edgeVertex_mem (some e)) (G.edgeVertex_mem e)

private theorem insert_edgeComponent_none (G : FiniteUndirectedMultigraph V E) (a b : V) :
    (G.insertEdge a b).edgeComponent none = (G.insertEdge a b).componentOf a := by
  exact (G.insertEdge a b).componentOf_eq_of_mem_endpoints
    ((G.insertEdge a b).edgeVertex_mem none) (Sym2.mem_mk_left a b)

/-- A new collision joins exactly the two old particle components. -/
theorem alexanderClusterParticles_insert (G : FiniteUndirectedMultigraph V E) (a b : V) :
    alexanderClusterParticles (G.insertEdge a b) a =
      alexanderClusterParticles G a ∪ alexanderClusterParticles G b := by
  classical
  ext x
  simp only [alexanderClusterParticles, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, insert_component_first]

/-- The merged collision carrier contains the new identity and exactly the
old identities from the two joined components. -/
theorem alexanderClusterCollisions_insert (G : FiniteUndirectedMultigraph V E) (a b : V) :
    alexanderClusterCollisions (G.insertEdge a b) a =
      insert none ((alexanderClusterCollisions G a ∪ alexanderClusterCollisions G b).image
        some) := by
  classical
  ext e
  cases e with
  | none => simp [alexanderClusterCollisions, insert_edgeComponent_none]
  | some e =>
      simp only [alexanderClusterCollisions, Finset.mem_filter, Finset.mem_univ, true_and,
        insert_edgeComponent_some, insert_component_first, Finset.mem_insert,
        Option.some_ne_none, false_or, Finset.mem_image, Finset.mem_union,
        Option.some.injEq, exists_eq_right]
      rfl

/-- Components not meeting either colliding particle retain their particle carrier. -/
theorem alexanderClusterParticles_insert_other (G : FiniteUndirectedMultigraph V E)
    (a b p : V) (ha : G.componentOf p ≠ G.componentOf a)
    (hb : G.componentOf p ≠ G.componentOf b) :
    alexanderClusterParticles (G.insertEdge a b) p = alexanderClusterParticles G p := by
  classical
  ext x
  simp only [alexanderClusterParticles, Finset.mem_filter, Finset.mem_univ, true_and,
    insert_component_other G a b p x ha hb]

/-- Unaffected components keep precisely their old collision identities. -/
theorem alexanderClusterCollisions_insert_other (G : FiniteUndirectedMultigraph V E)
    (a b p : V) (ha : G.componentOf p ≠ G.componentOf a)
    (hb : G.componentOf p ≠ G.componentOf b) :
    alexanderClusterCollisions (G.insertEdge a b) p =
      (alexanderClusterCollisions G p).image some := by
  classical
  ext e
  cases e with
  | none =>
      simp only [alexanderClusterCollisions, Finset.mem_filter, Finset.mem_univ, true_and,
        insert_edgeComponent_none, insert_component_other G a b p a ha hb,
        Finset.mem_image, Option.some_ne_none, and_false, exists_false, iff_false]
      exact Ne.symm ha
  | some e =>
      simp only [alexanderClusterCollisions, Finset.mem_filter, Finset.mem_univ, true_and,
        insert_edgeComponent_some, insert_component_other G a b p (G.edgeVertex e) ha hb,
        Finset.mem_image, Option.some.injEq, exists_eq_right]
      rfl

/-- The two particle carriers are disjoint exactly when the components differ. -/
theorem alexanderClusterParticles_disjoint (G : FiniteUndirectedMultigraph V E)
    {a b : V} (hne : G.componentOf a ≠ G.componentOf b) :
    Disjoint (alexanderClusterParticles G a) (alexanderClusterParticles G b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [alexanderClusterParticles, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact hne (hx.symm.trans hy)

/-- Distinct components cannot share a collision identity. -/
theorem alexanderClusterCollisions_disjoint (G : FiniteUndirectedMultigraph V E)
    {a b : V} (hne : G.componentOf a ≠ G.componentOf b) :
    Disjoint (alexanderClusterCollisions G a) (alexanderClusterCollisions G b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [alexanderClusterCollisions, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact hne (hx.symm.trans hy)

/-- An internal collision leaves the number of particles fixed and adds
exactly one recollision, including a repeated collision of the same pair. -/
theorem alexanderCluster_insert_same_counts (G : FiniteUndirectedMultigraph V E)
    {a b : V} (heq : G.componentOf a = G.componentOf b) :
    (alexanderClusterParticles (G.insertEdge a b) a).card =
        (alexanderClusterParticles G a).card ∧
      alexanderClusterExcess (G.insertEdge a b) a = alexanderClusterExcess G a + 1 := by
  classical
  have hp : alexanderClusterParticles G b = alexanderClusterParticles G a := by
    simp only [alexanderClusterParticles, heq]
  have he : alexanderClusterCollisions G b = alexanderClusterCollisions G a := by
    simp only [alexanderClusterCollisions, heq]
  have hc : (alexanderClusterCollisions (G.insertEdge a b) a).card =
      (alexanderClusterCollisions G a).card + 1 := by
    rw [alexanderClusterCollisions_insert, he, Finset.union_self,
      Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Option.some_injective E)]
    simp
  have hv : (alexanderClusterParticles (G.insertEdge a b) a).card =
      (alexanderClusterParticles G a).card := by
    rw [alexanderClusterParticles_insert, hp, Finset.union_self]
  refine ⟨hv, ?_⟩
  simp only [alexanderClusterExcess, hc, hv, Nat.cast_add, Nat.cast_one]
  omega

/-- Joining different components adds their particle counts and their
recollision numbers. The joining collision itself creates no new cycle. -/
theorem alexanderCluster_insert_distinct_counts (G : FiniteUndirectedMultigraph V E)
    {a b : V} (hne : G.componentOf a ≠ G.componentOf b) :
    (alexanderClusterParticles (G.insertEdge a b) a).card =
        (alexanderClusterParticles G a).card + (alexanderClusterParticles G b).card ∧
      alexanderClusterExcess (G.insertEdge a b) a =
        alexanderClusterExcess G a + alexanderClusterExcess G b := by
  classical
  have hc : (alexanderClusterCollisions (G.insertEdge a b) a).card =
      (alexanderClusterCollisions G a).card + (alexanderClusterCollisions G b).card + 1 := by
    rw [alexanderClusterCollisions_insert, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ (Option.some_injective E),
      Finset.card_union_of_disjoint (alexanderClusterCollisions_disjoint G hne)]
    simp
  have hv : (alexanderClusterParticles (G.insertEdge a b) a).card =
      (alexanderClusterParticles G a).card + (alexanderClusterParticles G b).card := by
    rw [alexanderClusterParticles_insert,
      Finset.card_union_of_disjoint (alexanderClusterParticles_disjoint G hne)]
  refine ⟨hv, ?_⟩
  simp only [alexanderClusterExcess, hc, hv, Nat.cast_add, Nat.cast_one]
  omega

end Boltzmann.HardSphere
