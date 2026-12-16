module

public import Boltzmann.Combinatorics.FiniteMultigraph

/-!
# Injective bounded-slot addresses in an actual ranked forest

Source application: Proposition 7.2, proof part 2. An actual ranked forest
and injective local child slots construct every vertex's root and reverse
slot path by rank recursion. Equal addresses imply equal original vertices.
The hypotheses concern only local edge incidence/orientation and child
slots; no graph encoding, injective address or enumeration is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate

open Classical
variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
variable {G : FiniteUndirectedMultigraph Vertex Edge}
noncomputable section

def edgeSlot (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (edge : Edge) : Fin k := slots (certificate.edgeParent edge) ⟨edge, rfl⟩

private theorem slot_eq_implies_edge_eq (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    {firstParent secondParent : Vertex}
    (first : {edge : Edge // certificate.edgeParent edge = firstParent})
    (second : {edge : Edge // certificate.edgeParent edge = secondParent})
    (parents : firstParent = secondParent)
    (same : slots firstParent first = slots secondParent second) : first.1 = second.1 := by
  subst secondParent
  exact congrArg Subtype.val ((slots firstParent).injective same)

/-- A root and a reverse path of local child slots. Its recursion follows
the actual parent and terminates by the proved strict decrease in rank. -/
def address (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (vertex : Vertex) : Vertex × List (Fin k) :=
  if incoming : ∃ edge : Edge, certificate.edgeChild edge = vertex then
    let edge := Classical.choose incoming
    let previous := address certificate slots (certificate.edgeParent edge)
    (previous.1, edgeSlot certificate slots edge :: previous.2)
  else (vertex, [])
termination_by certificate.rank vertex
decreasing_by
  have smaller := certificate.rank_decreases (Classical.choose incoming)
  rw [Classical.choose_spec incoming] at smaller
  exact smaller

/-- An original root has its own empty address. -/
theorem address_root (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (vertex : Vertex) (root : ¬ ∃ edge : Edge, certificate.edgeChild edge = vertex) :
    certificate.address slots vertex = (vertex, []) := by
  rw [address, dite_eq_right root]

/-- Each actual edge prepends exactly its parent's local child slot. -/
theorem address_child (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (edge : Edge) :
    certificate.address slots (certificate.edgeChild edge) =
      ((certificate.address slots (certificate.edgeParent edge)).1,
        slots (certificate.edgeParent edge) ⟨edge, rfl⟩ ::
          (certificate.address slots (certificate.edgeParent edge)).2) := by
  have incoming : ∃ other : Edge, certificate.edgeChild other = certificate.edgeChild edge :=
    ⟨edge, rfl⟩
  have picked : Classical.choose incoming = edge :=
    certificate.edgeChild_injective (Classical.choose_spec incoming)
  rw [address, dite_eq_left incoming]
  dsimp only
  rw [picked]
  rfl

/-- Root and bounded local slot path recover the original vertex. The
proof uses rank decrease and the injective actual sibling slots. -/
theorem address_injective (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k) :
    Function.Injective (certificate.address slots) := by
  have recover : ∀ n (first second : Vertex),
      certificate.rank first + certificate.rank second = n →
      certificate.address slots first = certificate.address slots second → first = second := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n inductionHypothesis =>
      intro first second ranks same
      by_cases firstIncoming : ∃ edge : Edge, certificate.edgeChild edge = first
      · obtain ⟨firstEdge, rfl⟩ := firstIncoming
        by_cases secondIncoming : ∃ edge : Edge, certificate.edgeChild edge = second
        · obtain ⟨secondEdge, rfl⟩ := secondIncoming
          rw [certificate.address_child slots, certificate.address_child slots] at same
          have roots := congrArg Prod.fst same
          dsimp only at roots
          have paths := List.cons.inj (congrArg Prod.snd same)
          have parentSame : certificate.edgeParent firstEdge = certificate.edgeParent secondEdge := by
            have smaller : certificate.rank (certificate.edgeParent firstEdge) +
                certificate.rank (certificate.edgeParent secondEdge) < n := by
              have firstSmaller := certificate.rank_decreases firstEdge
              have secondSmaller := certificate.rank_decreases secondEdge
              omega
            exact inductionHypothesis _ smaller
              (certificate.edgeParent firstEdge) (certificate.edgeParent secondEdge) rfl
              (Prod.ext roots paths.2)
          have edgeSame : firstEdge = secondEdge :=
            slot_eq_implies_edge_eq certificate slots ⟨firstEdge, rfl⟩ ⟨secondEdge, rfl⟩ parentSame paths.1
          exact congrArg certificate.edgeChild edgeSame
        · rw [certificate.address_child slots,
            certificate.address_root slots second secondIncoming] at same
          have impossible := congrArg Prod.snd same
          cases impossible
      · by_cases secondIncoming : ∃ edge : Edge, certificate.edgeChild edge = second
        · obtain ⟨secondEdge, rfl⟩ := secondIncoming
          rw [certificate.address_root slots first firstIncoming,
            certificate.address_child slots] at same
          have impossible := congrArg Prod.snd same
          cases impossible
        · rw [certificate.address_root slots first firstIncoming,
            certificate.address_root slots second secondIncoming] at same
          exact congrArg Prod.fst same
  intro first second same
  exact recover _ first second rfl same

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate
