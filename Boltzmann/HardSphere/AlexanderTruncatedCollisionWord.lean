module

public import Boltzmann.HardSphere.AlexanderTruncatedComponentUpdate
public import Boltzmann.HardSphere.AlexanderBackwardWord

/-!
# The truncation invariant on genuine collision-word carriers

The list is stored backwards, as in `ActualBackwardCollisionWord`. Its last
event is added to the graph of all earlier events. Edge identities are list
positions, represented recursively by `Option`, so parallel collisions are
never collapsed. The graph, its components and its integer cycle counts are
computed, not certified by an oracle.

This translates the induction in the supplied Alexander proof: the two
branches of the particle-count truncation gate preserve both component bounds.
The final connection to a history-local governing property is separate; this
module does not assert that an arbitrary actual trajectory obeys this gate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open FiniteUndirectedMultigraph

/-- An event identity for each position of a reverse chronological word. -/
def AlexanderCollisionWordEdge {N : ℕ} : List (AlexanderBackwardPair N) → Type
  | [] => Empty
  | _ :: word => Option (AlexanderCollisionWordEdge word)

/-- Finiteness is constructed recursively from the literal event positions. -/
instance alexanderCollisionWordEdgeFintype {N : ℕ} :
    (word : List (AlexanderBackwardPair N)) → Fintype (AlexanderCollisionWordEdge word)
  | [] => inferInstanceAs (Fintype Empty)
  | _ :: word => @instFintypeOption _ (alexanderCollisionWordEdgeFintype word)

/-- The actual particle/collision multigraph of the word, including isolated particles. -/
def alexanderCollisionWordGraph {N : ℕ} :
    (word : List (AlexanderBackwardPair N)) →
      FiniteUndirectedMultigraph (Fin N) (AlexanderCollisionWordEdge word)
  | [] => ⟨Empty.elim⟩
  | p :: word => (alexanderCollisionWordGraph word).insertEdge p.1.1 p.1.2

/-- Every position contributes one collision, including repeated unordered pairs. -/
theorem card_alexanderCollisionWordEdge {N : ℕ} (word : List (AlexanderBackwardPair N)) :
    Fintype.card (AlexanderCollisionWordEdge word) = word.length := by
  induction word with
  | nil => rfl
  | cons p word ih =>
      change Fintype.card (Option (AlexanderCollisionWordEdge word)) = word.length + 1
      rw [Fintype.card_option, ih]

/-- Both branches of equation (4.2), using the particle count of Proposition
4.5(5) and integer subtraction in the same-component branch. -/
def AlexanderTruncatedGraphGate {V E : Type} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E) (Λ Γ : ℕ) (a b : V) : Prop :=
  (G.componentOf a = G.componentOf b ∧ alexanderClusterExcess G a ≤ (Γ : ℤ) - 1) ∨
    (G.componentOf a ≠ G.componentOf b ∧
      (alexanderClusterParticles G a).card + (alexanderClusterParticles G b).card ≤ Λ ∧
      alexanderClusterExcess G a + alexanderClusterExcess G b ≤ (Γ : ℤ))

/-- Every genuine component satisfies the particle-count and recollision bounds. -/
def AlexanderTruncatedGraphInvariant {V E : Type} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E) (Λ Γ : ℕ) : Prop :=
  ∀ p, (alexanderClusterParticles G p).card ≤ Λ ∧ alexanderClusterExcess G p ≤ (Γ : ℤ)

/-- The truncation decision does not depend on an orientation of the particle pair. -/
theorem alexanderTruncatedGraphGate_comm {V E : Type} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E) (Λ Γ : ℕ) (a b : V) :
    AlexanderTruncatedGraphGate G Λ Γ a b ↔ AlexanderTruncatedGraphGate G Λ Γ b a := by
  have equal (h : G.componentOf a = G.componentOf b) :
      alexanderClusterExcess G a = alexanderClusterExcess G b := by
    simp only [alexanderClusterExcess, alexanderClusterCollisions, alexanderClusterParticles, h]
  unfold AlexanderTruncatedGraphGate
  constructor
  · rintro (⟨h, bound⟩ | ⟨h, size, rank⟩)
    · exact Or.inl ⟨h.symm, by rwa [← equal h]⟩
    · exact Or.inr ⟨h.symm, by omega, by omega⟩
  · rintro (⟨h, bound⟩ | ⟨h, size, rank⟩)
    · exact Or.inl ⟨h.symm, by rwa [equal h.symm]⟩
    · exact Or.inr ⟨h.symm, by omega, by omega⟩

/-- The one-collision preservation step asserted in the supplied proof of
part (5). All three cases, including untouched components, are proved from
the exact component carriers. -/
theorem alexanderTruncatedGraphInvariant_insert {V E : Type} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E) {Λ Γ : ℕ} {a b : V}
    (before : AlexanderTruncatedGraphInvariant G Λ Γ)
    (allowed : AlexanderTruncatedGraphGate G Λ Γ a b) :
    AlexanderTruncatedGraphInvariant (G.insertEdge a b) Λ Γ := by
  have merged : (alexanderClusterParticles (G.insertEdge a b) a).card ≤ Λ ∧
      alexanderClusterExcess (G.insertEdge a b) a ≤ (Γ : ℤ) := by
    rcases allowed with ⟨same, rank⟩ | ⟨different, size, rank⟩
    · obtain ⟨particles, excess⟩ := alexanderCluster_insert_same_counts G same
      rw [particles, excess]
      exact ⟨(before a).1, by omega⟩
    · obtain ⟨particles, excess⟩ := alexanderCluster_insert_distinct_counts G different
      rw [particles, excess]
      exact ⟨size, rank⟩
  intro p
  by_cases joined : (G.insertEdge a b).componentOf p = (G.insertEdge a b).componentOf a
  · simpa only [alexanderClusterExcess, alexanderClusterCollisions,
      alexanderClusterParticles, joined] using merged
  · have ha : G.componentOf p ≠ G.componentOf a := by
      intro eq
      exact joined (congrArg (G.componentMapInsertEdge a b) eq)
    have hb : G.componentOf p ≠ G.componentOf b := by
      intro eq
      apply joined
      exact (congrArg (G.componentMapInsertEdge a b) eq).trans
        (((G.insertEdge a b).componentOf_eq_iff b a).mpr
          (G.sameComponent_insertEdge_endpoints a b).symm)
    have hp := alexanderClusterParticles_insert_other G a b p ha hb
    have he := alexanderClusterCollisions_insert_other G a b p ha hb
    simpa only [alexanderClusterExcess, hp, he,
      Finset.card_image_of_injective _ (Option.some_injective E)] using before p

/-- A word obeys the literal gate at every chronological insertion. This
is a decidable combinatorial predicate on the actual list, not a certificate
containing its desired invariant. -/
def AlexanderTruncatedCollisionWord {N : ℕ} (Λ Γ : ℕ) :
    List (AlexanderBackwardPair N) → Prop
  | [] => True
  | p :: word => AlexanderTruncatedCollisionWord Λ Γ word ∧
      AlexanderTruncatedGraphGate (alexanderCollisionWordGraph word) Λ Γ p.1.1 p.1.2

private theorem empty_component_iff {N : ℕ} (a b : Fin N) :
    (alexanderCollisionWordGraph []).componentOf a =
      (alexanderCollisionWordGraph []).componentOf b ↔ a = b := by
  rw [componentOf_eq_iff]
  constructor
  · intro h
    induction h with
    | rel x y h => exact Empty.elim h.choose
    | refl x => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact Relation.EqvGen.refl _

/-- Singleton components at empty history give the base case. The explicit
`1 ≤ Λ` is necessary when there are particles; it is not silently assumed. -/
theorem alexanderTruncatedGraphInvariant_nil {N Λ Γ : ℕ} (hΛ : 1 ≤ Λ) :
    AlexanderTruncatedGraphInvariant (alexanderCollisionWordGraph (N := N) []) Λ Γ := by
  intro p
  have particles : alexanderClusterParticles (alexanderCollisionWordGraph []) p = {p} := by
    ext x
    simp [alexanderClusterParticles, empty_component_iff]
  have collisions : alexanderClusterCollisions (alexanderCollisionWordGraph []) p = ∅ := by
    ext e
    exact Empty.elim e
  simp only [alexanderClusterExcess, particles, collisions, Finset.card_empty,
    Finset.card_singleton, Nat.cast_zero, Nat.cast_one]
  exact ⟨hΛ, by omega⟩

/-- Induction over the true sequence of collisions proves both cluster bounds. -/
theorem AlexanderTruncatedCollisionWord.invariant {N Λ Γ : ℕ} (hΛ : 1 ≤ Λ)
    {word : List (AlexanderBackwardPair N)} (allowed : AlexanderTruncatedCollisionWord Λ Γ word) :
    AlexanderTruncatedGraphInvariant (alexanderCollisionWordGraph word) Λ Γ := by
  induction word with
  | nil => exact alexanderTruncatedGraphInvariant_nil hΛ
  | cons p word ih =>
      exact alexanderTruncatedGraphInvariant_insert _ (ih allowed.1) allowed.2

/-- The initial lemma of `Alexander.tex` on its explicit finite history
carrier: there are at most `N - 1 + Γ * N` accepted collisions. -/
theorem AlexanderTruncatedCollisionWord.length_le {N Λ Γ : ℕ} (hΛ : 1 ≤ Λ)
    {word : List (AlexanderBackwardPair N)} (allowed : AlexanderTruncatedCollisionWord Λ Γ word) :
    word.length ≤ N - 1 + Γ * N := by
  by_cases hN : 0 < N
  · let G := alexanderCollisionWordGraph word
    have invariant := allowed.invariant hΛ
    have ranks : G.circuitRank ≤ (Γ : ℤ) * Fintype.card G.Component := by
      rw [← G.sum_circuitRank_componentSubgraph]
      calc
        (∑ c : G.Component, (G.componentSubgraph c).circuitRank) ≤ ∑ _c : G.Component, (Γ : ℤ) := by
          apply Finset.sum_le_sum
          intro c _
          have bound := (invariant (G.componentRepresentative c)).2
          rw [alexanderClusterExcess_eq_circuitRank] at bound
          change (G.componentSubgraph (G.componentOf (G.componentRepresentative c))).circuitRank ≤ _ at bound
          have representative : G.componentOf (G.componentRepresentative c) = c := Quotient.out_eq c
          rwa [representative] at bound
        _ = (Γ : ℤ) * Fintype.card G.Component := by simp [mul_comm]
    have components : Fintype.card G.Component ≤ N := by
      simpa only [Fintype.card_fin] using G.card_component_le_card_vertex
    have positive : 0 < Fintype.card G.Component :=
      Fintype.card_pos_iff.mpr ⟨G.componentOf ⟨0, hN⟩⟩
    have scaled : (Γ : ℤ) * Fintype.card G.Component ≤ (Γ : ℤ) * N := by
      exact_mod_cast Nat.mul_le_mul_left Γ components
    have hlength : (word.length : ℤ) - N + Fintype.card G.Component = G.circuitRank := by
      simp only [circuitRank, G, card_alexanderCollisionWordEdge, Fintype.card_fin]
    have castSub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
      omega
    have target : (word.length : ℤ) ≤ (N - 1 : ℕ) + (Γ * N : ℕ) := by
      push_cast
      omega
    exact_mod_cast target
  · have zero : N = 0 := by omega
    subst N
    cases word with
    | nil => simp
    | cons p word => exact Fin.elim0 p.1.1

end Boltzmann.HardSphere
