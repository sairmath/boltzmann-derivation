module

public import Boltzmann.HardSphere.AlexanderIncomingReductionEvents
public import Boltzmann.HardSphere.AlexanderReductionLineBijection

/-!
# The source collision graph and the actual incoming collision graph

The vertices are the source's literal particle lines and the actual physical
particle labels. The edges are its literal C-atoms and the actual collision
times. The proved physical line bijection, genuine event correspondence and
unordered endpoint law assemble into an actual multigraph isomorphism.

Global trajectory admissibility is retained because it closes the terminal
position germ in the line bijection. Terminal collision freedom is separate:
it identifies the closed reduction event carrier with the strictly incoming
history at the horizon. Finite event enumeration is derived, not assumed.
Overlaps do not become graph edges, and repeated physical particle pairs do
not identify distinct events.

The consequences concern the line/collision graph's Euler excess. They do
not identify this quantity with the source bond-based recollision number.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.TopologicalReduction

open Boltzmann.HardSphere Boltzmann.Combinatorics
open scoped NNReal

variable {d N : ℕ} {data : MoleculeData} {ε : ℝ}
  {γ : RawTrajectory d N} {τ : ℝ≥0}

/-- The actual incoming event carrier is finite by the genuine C-atom/event
equivalence. No physical finiteness assumption is added. -/
@[reducible]
def incomingCollisionTimeFintype
    (reduction : TopologicalReduction data ε γ τ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ)) :
    Fintype (AlexanderIncomingCollisionTime ε γ (reductionHorizon data τ)) :=
  Fintype.ofEquiv data.incidence.CollisionAtom
    (reduction.alexanderAllCollisionAtomsIncomingEquiv terminalFree)

/-- Literal source lines and collision atoms give the same graph as actual
physical particles and strict incoming collision times, including isolated
particles and distinct events on the same unordered pair. -/
def incomingCollisionGraphIso
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ)) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    FiniteUndirectedMultigraphIso
      (data.incidence.cCollisionLineGraph reduction.moleculeWellFormed.atomsHaveTwoBottomPorts)
      (alexanderIncomingCollisionGraph ε γ (reductionHorizon data τ)) := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  refine
    { vertexEquiv := reduction.lineParticleEquiv admissible
      edgeEquiv := reduction.alexanderAllCollisionAtomsIncomingEquiv terminalFree
      endpoints_map := ?_ }
  intro atom
  obtain ⟨normal, collision⟩ := alexanderIncomingCollisionPair_spec
    (reduction.alexanderAllCollisionAtomsIncomingEquiv terminalFree atom)
  rw [alexanderIncomingCollisionGraph_endpoints _ collision]
  have atEvent : CollisionAtPair ε γ (reduction.events.collisionEquiv atom).time
      (alexanderIncomingCollisionPair
        (reduction.alexanderAllCollisionAtomsIncomingEquiv terminalFree atom)).1.1
      (alexanderIncomingCollisionPair
        (reduction.alexanderAllCollisionAtomsIncomingEquiv terminalFree atom)).1.2 normal := by
    simpa only [reduction.alexanderAllCollisionAtomsIncomingEquiv_time,
      reduction.collision_eventTime] using collision
  exact (reduction.lineEndpoints_map_lineParticle atom atEvent).symm

/-- The graph's vertex equivalence is the already proved physical owner of
each line, not an arbitrary equinumerous relabeling. -/
theorem incomingCollisionGraphIso_vertex
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ))
    (line : data.incidence.Line) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    (reduction.incomingCollisionGraphIso admissible terminalFree).vertexEquiv line =
      reduction.lineParticle line := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  rfl

/-- Every edge is sent to its literal collision time. -/
theorem incomingCollisionGraphIso_eventTime
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ))
    (atom : data.incidence.CollisionAtom) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    ((reduction.incomingCollisionGraphIso admissible terminalFree).edgeEquiv atom).1 =
      reduction.events.eventTime atom.1 := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  exact reduction.alexanderAllCollisionAtomsIncomingEquiv_time terminalFree atom

/-- Restricting the true graph isomorphism gives an equivalence of the
literal line/particle identities in corresponding clusters. -/
def incomingClusterParticleEquiv
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ))
    (line : data.incidence.Line) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    ↥(alexanderClusterParticles
      (data.incidence.cCollisionLineGraph reduction.moleculeWellFormed.atomsHaveTwoBottomPorts)
      line) ≃
    ↥(alexanderClusterParticles (alexanderIncomingCollisionGraph ε γ (reductionHorizon data τ))
      (reduction.lineParticle line)) := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  exact alexanderClusterParticleEquiv
    (reduction.incomingCollisionGraphIso admissible terminalFree) line

/-- Restricting the actual event equivalence retains each individual
collision in the corresponding physical cluster. -/
def incomingClusterCollisionEquiv
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ))
    (line : data.incidence.Line) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    ↥(alexanderClusterCollisions
      (data.incidence.cCollisionLineGraph reduction.moleculeWellFormed.atomsHaveTwoBottomPorts)
      line) ≃
    ↥(alexanderClusterCollisions (alexanderIncomingCollisionGraph ε γ (reductionHorizon data τ))
      (reduction.lineParticle line)) := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  exact alexanderClusterCollisionEquiv
    (reduction.incomingCollisionGraphIso admissible terminalFree) line

/-- Cluster counts agree as consequences of the two literal carrier
equivalences; counts are not used to identify either carrier. -/
theorem incomingCluster_counts
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ))
    (line : data.incidence.Line) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    let source := data.incidence.cCollisionLineGraph
      reduction.moleculeWellFormed.atomsHaveTwoBottomPorts
    let target := alexanderIncomingCollisionGraph ε γ (reductionHorizon data τ)
    (alexanderClusterParticles source line).card =
        (alexanderClusterParticles target (reduction.lineParticle line)).card ∧
      (alexanderClusterCollisions source line).card =
        (alexanderClusterCollisions target (reduction.lineParticle line)).card := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  exact ⟨alexanderClusterParticles_card_eq_of_iso
      (reduction.incomingCollisionGraphIso admissible terminalFree) line,
    alexanderClusterCollisions_card_eq_of_iso
      (reduction.incomingCollisionGraphIso admissible terminalFree) line⟩

/-- The source line/collision Euler excess is the exact physical particle
and collision-time excess in the corresponding component. -/
theorem incomingClusterExcess_eq
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ))
    (line : data.incidence.Line) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    alexanderClusterExcess
        (data.incidence.cCollisionLineGraph reduction.moleculeWellFormed.atomsHaveTwoBottomPorts)
        line =
      alexanderClusterExcess (alexanderIncomingCollisionGraph ε γ (reductionHorizon data τ))
        (reduction.lineParticle line) := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  exact alexanderClusterExcess_eq_of_iso
    (reduction.incomingCollisionGraphIso admissible terminalFree) line

/-- The two literal collision multigraphs have the same total circuit rank.
This is not yet a comparison with the molecule's bond graph. -/
theorem incomingCollisionGraph_circuitRank_eq
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ)) :
    letI := reduction.incomingCollisionTimeFintype terminalFree
    (data.incidence.cCollisionLineGraph
        reduction.moleculeWellFormed.atomsHaveTwoBottomPorts).circuitRank =
      (alexanderIncomingCollisionGraph ε γ (reductionHorizon data τ)).circuitRank := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  exact (reduction.incomingCollisionGraphIso admissible terminalFree).circuitRank_eq

end Boltzmann.Molecule.TopologicalReduction
