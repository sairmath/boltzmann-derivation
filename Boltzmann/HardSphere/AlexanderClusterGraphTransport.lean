module

public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.HardSphere.AlexanderTruncatedCollisionWord

/-!
# Transport of the literal Alexander cluster carriers

A genuine multigraph isomorphism transports particles and collision identities
inside each connected component. Cardinalities and Euler excess are consequences
of those equivalences, not a way to manufacture a correspondence. In particular,
parallel collisions and isolated particles survive the transport.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open FiniteUndirectedMultigraph

universe u v u' v'

variable {V : Type u} {E : Type v} {V' : Type u'} {E' : Type v'}
  [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
  {source : FiniteUndirectedMultigraph V E}
  {target : FiniteUndirectedMultigraph V' E'}

/-- An edge and its image belong to the corresponding literal components. -/
theorem alexanderEdgeComponent_map_of_iso
    (iso : FiniteUndirectedMultigraphIso source target) (e : E) :
    target.edgeComponent (iso.edgeEquiv e) = iso.componentEquiv (source.edgeComponent e) := by
  change target.componentOf (target.edgeVertex (iso.edgeEquiv e)) =
    target.componentOf (iso.vertexEquiv (source.edgeVertex e))
  apply target.componentOf_eq_of_mem_endpoints (target.edgeVertex_mem (iso.edgeEquiv e))
  rw [iso.endpoints_map]
  exact Sym2.mem_map.mpr ⟨source.edgeVertex e, source.edgeVertex_mem e, rfl⟩

/-- Equality of particle components is reflected as well as preserved. -/
theorem alexanderComponentOf_eq_iff_of_iso
    (iso : FiniteUndirectedMultigraphIso source target) (a b : V) :
    target.componentOf (iso.vertexEquiv a) = target.componentOf (iso.vertexEquiv b) ↔
      source.componentOf a = source.componentOf b := by
  rw [← iso.componentEquiv_componentOf a, ← iso.componentEquiv_componentOf b]
  exact iso.componentEquiv.injective.eq_iff

/-- Literal particle identities in a cluster are transported by the vertex map. -/
def alexanderClusterParticleEquiv
    (iso : FiniteUndirectedMultigraphIso source target) (p : V) :
    ↥(alexanderClusterParticles source p) ≃
      ↥(alexanderClusterParticles target (iso.vertexEquiv p)) :=
  iso.vertexEquiv.subtypeEquiv fun q => by
    simp only [alexanderClusterParticles, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (alexanderComponentOf_eq_iff_of_iso iso q p).symm

/-- Literal collision identities in a cluster are transported by the edge map. -/
def alexanderClusterCollisionEquiv
    (iso : FiniteUndirectedMultigraphIso source target) (p : V) :
    ↥(alexanderClusterCollisions source p) ≃
      ↥(alexanderClusterCollisions target (iso.vertexEquiv p)) :=
  iso.edgeEquiv.subtypeEquiv fun e => by
    simp only [alexanderClusterCollisions, Finset.mem_filter, Finset.mem_univ, true_and,
      alexanderEdgeComponent_map_of_iso iso,
      ← iso.componentEquiv_componentOf p]
    exact iso.componentEquiv.injective.eq_iff.symm

/-- Particle counts agree because the literal cluster carriers are equivalent. -/
theorem alexanderClusterParticles_card_eq_of_iso
    (iso : FiniteUndirectedMultigraphIso source target) (p : V) :
    (alexanderClusterParticles source p).card =
      (alexanderClusterParticles target (iso.vertexEquiv p)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (alexanderClusterParticleEquiv iso p)

/-- Collision counts agree without collapsing repeated unordered pairs. -/
theorem alexanderClusterCollisions_card_eq_of_iso
    (iso : FiniteUndirectedMultigraphIso source target) (p : V) :
    (alexanderClusterCollisions source p).card =
      (alexanderClusterCollisions target (iso.vertexEquiv p)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (alexanderClusterCollisionEquiv iso p)

/-- The integral Euler excess agrees on the corresponding physical component. -/
theorem alexanderClusterExcess_eq_of_iso
    (iso : FiniteUndirectedMultigraphIso source target) (p : V) :
    alexanderClusterExcess source p = alexanderClusterExcess target (iso.vertexEquiv p) := by
  simp only [alexanderClusterExcess, alexanderClusterParticles_card_eq_of_iso iso,
    alexanderClusterCollisions_card_eq_of_iso iso]

/-- Both branches of the actual computed truncation gate are invariant under
carrier-exact transport; no gate or rank equality is an extra premise. -/
theorem alexanderTruncatedGraphGate_iff_of_iso
    {V E V' E' : Type} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    {source : FiniteUndirectedMultigraph V E} {target : FiniteUndirectedMultigraph V' E'}
    (iso : FiniteUndirectedMultigraphIso source target) (Λ Γ : ℕ) (a b : V) :
    AlexanderTruncatedGraphGate source Λ Γ a b ↔
      AlexanderTruncatedGraphGate target Λ Γ (iso.vertexEquiv a) (iso.vertexEquiv b) := by
  simp only [AlexanderTruncatedGraphGate, ne_eq, alexanderComponentOf_eq_iff_of_iso iso,
    ← alexanderClusterParticles_card_eq_of_iso iso, ← alexanderClusterExcess_eq_of_iso iso]

/-- The cluster bounds transport in both directions along a genuine isomorphism. -/
theorem alexanderTruncatedGraphInvariant_iff_of_iso
    {V E V' E' : Type} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    {source : FiniteUndirectedMultigraph V E} {target : FiniteUndirectedMultigraph V' E'}
    (iso : FiniteUndirectedMultigraphIso source target) (Λ Γ : ℕ) :
    AlexanderTruncatedGraphInvariant source Λ Γ ↔ AlexanderTruncatedGraphInvariant target Λ Γ := by
  constructor
  · intro bounds p
    obtain ⟨q, rfl⟩ := iso.vertexEquiv.surjective p
    simpa only [← alexanderClusterParticles_card_eq_of_iso iso,
      ← alexanderClusterExcess_eq_of_iso iso] using bounds q
  · intro bounds p
    simpa only [← alexanderClusterParticles_card_eq_of_iso iso,
      ← alexanderClusterExcess_eq_of_iso iso] using bounds (iso.vertexEquiv p)

end Boltzmann.HardSphere
