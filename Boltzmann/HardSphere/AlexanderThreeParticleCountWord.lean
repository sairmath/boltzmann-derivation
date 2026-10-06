module

public import Boltzmann.HardSphere.AlexanderTruncatedCollisionWord

/-!
# The literal one-collision, three-particle word

The single edge joins particles 0 and 1; particle 2 is isolated. The gate
for the distinct components containing 0 and 2 therefore tests three
particles, with zero recollisions on both sides. Literal event identity and
graph connectivity are retained, not supplied as numerical premises.
Physical realization of this word is constructed separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open FiniteUndirectedMultigraph

/-- One genuine event position with its canonical unordered-pair orientation. -/
def alexanderSingleCollisionThreeParticleWord : List (AlexanderBackwardPair 3) :=
  [⟨(0, 1), by decide⟩]

private theorem empty_component_eq_iff (a b : Fin 3) :
    (alexanderCollisionWordGraph []).componentOf a =
      (alexanderCollisionWordGraph []).componentOf b ↔ a = b := by
  rw [componentOf_eq_iff]
  constructor
  · intro same
    induction same with
    | rel _ _ adjacent => exact Empty.elim adjacent.choose
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · rintro rfl
    exact Relation.EqvGen.refl _

private theorem single_component_eq_iff (a b : Fin 3) :
    (alexanderCollisionWordGraph alexanderSingleCollisionThreeParticleWord).componentOf a =
      (alexanderCollisionWordGraph alexanderSingleCollisionThreeParticleWord).componentOf b ↔
      a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  change (alexanderCollisionWordGraph []).componentMapInsertEdge 0 1
      ((alexanderCollisionWordGraph []).componentOf a) =
    (alexanderCollisionWordGraph []).componentMapInsertEdge 0 1
      ((alexanderCollisionWordGraph []).componentOf b) ↔ _
  rw [componentMapInsertEdge_eq_iff]
  simp only [empty_component_eq_iff]

/-- The actual component containing 0 has two particles and one event;
the component containing 2 has one particle and no events. Consequently
the existing graph gate is exactly `3 <= Lambda`, for every natural Gamma. -/
theorem alexanderSingleCollisionThreeParticleWord_gate_iff (Lambda Gamma : ℕ) :
    AlexanderTruncatedGraphGate
      (alexanderCollisionWordGraph alexanderSingleCollisionThreeParticleWord) Lambda Gamma 0 2 ↔
      3 ≤ Lambda := by
  let G := alexanderCollisionWordGraph alexanderSingleCollisionThreeParticleWord
  have different : G.componentOf 0 ≠ G.componentOf 2 := by
    change ¬ ((alexanderCollisionWordGraph alexanderSingleCollisionThreeParticleWord).componentOf 0 =
      (alexanderCollisionWordGraph alexanderSingleCollisionThreeParticleWord).componentOf 2)
    rw [single_component_eq_iff]
    simp
  have firstParticles : alexanderClusterParticles G 0 = {0, 1} := by
    ext p
    simp only [alexanderClusterParticles, Finset.mem_filter, Finset.mem_univ, true_and,
      G, single_component_eq_iff, Finset.mem_insert, Finset.mem_singleton]
    simp
  have secondParticles : alexanderClusterParticles G 2 = {2} := by
    ext p
    simp only [alexanderClusterParticles, Finset.mem_filter, Finset.mem_univ, true_and,
      G, single_component_eq_iff, Finset.mem_singleton]
    simp
  have edgeOwner : G.edgeComponent none = G.componentOf 0 :=
    G.componentOf_eq_of_mem_endpoints (G.edgeVertex_mem none) (Sym2.mem_mk_left _ _)
  have firstCollisions : alexanderClusterCollisions G 0 = {none} := by
    ext e
    cases e with
    | none =>
        apply iff_of_true
        · simp [alexanderClusterCollisions, edgeOwner]
        · exact Finset.mem_singleton_self _
    | some e => exact Empty.elim e
  have secondCollisions : alexanderClusterCollisions G 2 = ∅ := by
    ext e
    cases e with
    | none => simp [alexanderClusterCollisions, edgeOwner, different]
    | some e => exact Empty.elim e
  have firstCount : (alexanderClusterCollisions G 0).card = 1 := by
    rw [firstCollisions]
    exact Finset.card_singleton _
  change AlexanderTruncatedGraphGate G Lambda Gamma 0 2 ↔ _
  simp [AlexanderTruncatedGraphGate, different, alexanderClusterExcess,
    firstParticles, secondParticles, firstCount, secondCollisions]

end Boltzmann.HardSphere
