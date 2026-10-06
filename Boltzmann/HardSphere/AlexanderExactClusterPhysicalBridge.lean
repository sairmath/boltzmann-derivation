module

public import Boltzmann.HardSphere.AlexanderExactClusterExcess
public import Boltzmann.HardSphere.AlexanderReductionCollisionGraphIso

/-!
# Exact source clusters and actual physical incoming clusters

The source line and C-atom fibers are first identified with the literal
collision-graph fibers. The proved physical graph isomorphism then transports
their actual carriers to particle labels and collision times. For a C-molecule
the source's bond-based recollision number is therefore exactly the physical
incoming component's Euler excess, including isolated particles.

Global admissibility and terminal collision freedom remain explicit. The
latter compares the closed reduction carrier with the strictly incoming
event carrier; it is not silently applied at an actual collision time. This
module assumes neither a truncation bound nor an unproved source history
oracle, and does not identify the printed atom-count and particle-count gates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open Classical
open scoped NNReal

/-- Exact cluster lines are the very same line identities as the vertices
of the collision component anchored at that line. -/
theorem alexanderExactClusterLines_eq_clusterParticles
    (M : LabeledMolecule) (line : M.data.incidence.Line) :
    definition57ExactClusterLines M (definition57ExactClusterOfLine M line) =
      alexanderClusterParticles
        (M.data.incidence.cCollisionLineGraph M.wellFormed.atomsHaveTwoBottomPorts) line := by
  let graph := M.data.incidence.cCollisionLineGraph M.wellFormed.atomsHaveTwoBottomPorts
  let classes := M.data.incidence.alexanderCComponentEquivDeletedCluster
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
    M.wellFormed.atomsHaveTwoBottomPorts
  ext other
  simp only [definition57_mem_exactClusterLines_iff, alexanderClusterParticles,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change classes (graph.componentOf other) = classes (graph.componentOf line) ↔
    graph.componentOf other = graph.componentOf line
  exact classes.injective.eq_iff

/-- Exact cluster collisions are the same individual C-atom identities as
the collision component edges; repeated particle pairs remain distinct. -/
theorem alexanderExactClusterCAtoms_eq_clusterCollisions
    (M : LabeledMolecule) (line : M.data.incidence.Line) :
    definition57ExactClusterCAtoms M (definition57ExactClusterOfLine M line) =
      alexanderClusterCollisions
        (M.data.incidence.cCollisionLineGraph M.wellFormed.atomsHaveTwoBottomPorts) line := by
  let graph := M.data.incidence.cCollisionLineGraph M.wellFormed.atomsHaveTwoBottomPorts
  have owner : (M.data.incidence.alexanderCComponentEquivDeletedCluster
      M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
      M.wellFormed.atomsHaveTwoBottomPorts).symm
        (definition57ExactClusterOfLine M line) = graph.componentOf line :=
    (M.data.incidence.alexanderCComponentEquivDeletedCluster
      M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
      M.wellFormed.atomsHaveTwoBottomPorts).symm_apply_apply (graph.componentOf line)
  ext atom
  rw [definition57_mem_exactClusterCAtoms_iff]
  change (∃ (edge : M.data.incidence.Edge) (side : Side),
    M.data.incidence.deletedClusterOfEdge edge = definition57ExactClusterOfLine M line ∧
      M.data.incidence.EdgeAtAtomOnSide atom.1 side edge) ↔
        atom ∈ alexanderClusterCollisions graph line
  rw [M.data.incidence.alexanderDeletedClusterCAtom_iff_edgeInComponent
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
    M.wellFormed.atomsHaveTwoBottomPorts]
  rw [owner]
  change graph.EdgeInComponent (graph.componentOf line) atom ↔
    atom ∈ alexanderClusterCollisions graph line
  rw [graph.edgeInComponent_iff]
  simp only [alexanderClusterCollisions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The literal source cluster particle count equals the corresponding
physical particle count under the genuine reduction isomorphism. -/
theorem alexanderExactClusterParticleNumber_eq_incoming
    {d N : ℕ} (M : LabeledMolecule) {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction M.data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon M.data τ))
    (line : M.data.incidence.Line) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    definition57ExactClusterParticleNumber M (definition57ExactClusterOfLine M line) =
      (alexanderClusterParticles (alexanderIncomingCollisionGraph ε γ (reductionHorizon M.data τ))
        (reduction.lineParticle line)).card := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  rw [definition57ExactClusterParticleNumber, alexanderExactClusterLines_eq_clusterParticles]
  exact (reduction.incomingCluster_counts admissible terminalFree line).1

/-- The source's individual collision count equals the number of actual
incoming collision times in its physical particle component. -/
theorem alexanderExactClusterCollisionNumber_eq_incoming
    {d N : ℕ} (M : LabeledMolecule) {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction M.data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon M.data τ))
    (line : M.data.incidence.Line) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    (definition57ExactClusterCAtoms M (definition57ExactClusterOfLine M line)).card =
      (alexanderClusterCollisions (alexanderIncomingCollisionGraph ε γ (reductionHorizon M.data τ))
        (reduction.lineParticle line)).card := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  rw [alexanderExactClusterCAtoms_eq_clusterCollisions]
  exact (reduction.incomingCluster_counts admissible terminalFree line).2

/-- For a C-molecule, the source's exact bond-based recollision number is
the physical incoming collision/particle Euler excess, with all hypotheses
of the closed-to-strict carrier comparison explicit. -/
theorem alexanderExactClusterRecollisionNumber_eq_incoming
    {d N : ℕ} (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction M.data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon M.data τ))
    (line : M.data.incidence.Line) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    definition57ExactClusterRecollisionNumber M (definition57ExactClusterOfLine M line) =
      alexanderClusterExcess (alexanderIncomingCollisionGraph ε γ (reductionHorizon M.data τ))
        (reduction.lineParticle line) := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  rw [alexanderExactClusterRecollisionNumber_eq_collision_sub_particle_add_one M hC,
    alexanderExactClusterCollisionNumber_eq_incoming M reduction admissible terminalFree,
    alexanderExactClusterParticleNumber_eq_incoming M reduction admissible terminalFree]
  rfl

/-- Every exact cluster has a literal line anchor and the three corresponding
physical counts, including an atom-free singleton cluster. -/
theorem alexanderExactCluster_exists_physical_anchor
    {d N : ℕ} (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction M.data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon M.data τ))
    (cluster : Definition57ExactCluster M) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    ∃ line : M.data.incidence.Line,
      definition57ExactClusterOfLine M line = cluster ∧
      definition57ExactClusterParticleNumber M cluster =
        (alexanderClusterParticles (alexanderIncomingCollisionGraph ε γ (reductionHorizon M.data τ))
          (reduction.lineParticle line)).card ∧
      (definition57ExactClusterCAtoms M cluster).card =
        (alexanderClusterCollisions (alexanderIncomingCollisionGraph ε γ (reductionHorizon M.data τ))
          (reduction.lineParticle line)).card ∧
      definition57ExactClusterRecollisionNumber M cluster =
        alexanderClusterExcess (alexanderIncomingCollisionGraph ε γ (reductionHorizon M.data τ))
          (reduction.lineParticle line) := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  have positive := definition57ExactClusterParticleNumber_pos M cluster
  obtain ⟨line, member⟩ := Finset.card_pos.mp positive
  have owner := (definition57_mem_exactClusterLines_iff M cluster line).mp member
  refine ⟨line, owner, ?_, ?_, ?_⟩
  · rw [← owner]
    exact alexanderExactClusterParticleNumber_eq_incoming M reduction admissible terminalFree line
  · rw [← owner]
    exact alexanderExactClusterCollisionNumber_eq_incoming M reduction admissible terminalFree line
  · rw [← owner]
    exact alexanderExactClusterRecollisionNumber_eq_incoming M hC reduction admissible terminalFree line

end Boltzmann.HardSphere
