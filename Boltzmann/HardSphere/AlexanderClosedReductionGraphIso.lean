module

public import Boltzmann.HardSphere.AlexanderClosedIncomingEventEquiv
public import Boltzmann.HardSphere.AlexanderReductionLineBijection

/-!
# Closed reduction graphs as genuine incoming graphs

A closed reduction horizon may itself be a collision time. If an incoming
observation has exactly the collision times in that closed horizon, the
source's complete C-atom carrier maps to the incoming graph at that
observation without discarding a terminal event. The time-identity event
equivalence and proved physical line bijection preserve actual unordered
endpoints and all event identities.

The exact collision-time law is explicit in this generic transport module;
global physical collision finiteness supplies such an observation in the
separate gap theorem. No terminal collision freedom is assumed here.
Global trajectory admissibility remains explicit for the line bijection.
The source reduction and its maximal pieces remain at the original horizon;
this does not construct a reduction at the later observation.
Neither C-only atom kind nor a source bond-rank identity is required by this
graph assembly; overlaps are simply not collision-graph edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.TopologicalReduction

open Boltzmann.HardSphere Boltzmann.Combinatorics
open scoped NNReal

variable {d N : ℕ} {data : MoleculeData} {ε : ℝ}
  {γ : RawTrajectory d N} {τ S : ℝ≥0}

/-- Closed-horizon C-atoms correspond to the exact incoming event carrier
at any observation satisfying the displayed collision-time law. -/
def closedIncomingCollisionAtomEquiv
    (reduction : TopologicalReduction data ε γ τ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ)) :
    data.incidence.CollisionAtom ≃ AlexanderIncomingCollisionTime ε γ S :=
  reduction.events.collisionEquiv.trans (alexanderClosedIncomingEventEquiv exactTimes)

/-- The event correspondence keeps each source atom's literal physical time,
including a collision at the closed reduction horizon. -/
theorem closedIncomingCollisionAtomEquiv_time
    (reduction : TopologicalReduction data ε γ τ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (atom : data.incidence.CollisionAtom) :
    (reduction.closedIncomingCollisionAtomEquiv exactTimes atom).1 =
      reduction.events.eventTime atom.1 :=
  (alexanderClosedIncomingEventEquiv_time exactTimes (reduction.events.collisionEquiv atom)).trans
    (reduction.collision_eventTime atom).symm

/-- The finite source collision-atom carrier supplies an actual finite
incoming event enumeration; no additional finiteness premise is needed. -/
@[reducible]
def closedIncomingCollisionTimeFintype
    (reduction : TopologicalReduction data ε γ τ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ)) :
    Fintype (AlexanderIncomingCollisionTime ε γ S) :=
  Fintype.ofEquiv data.incidence.CollisionAtom
    (reduction.closedIncomingCollisionAtomEquiv exactTimes)

/-- The closed source collision graph and the exact incoming graph are
genuinely isomorphic, with physical line owners as vertices and literal
collision times as edges. -/
def closedIncomingCollisionGraphIso
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ)) :
    letI := reduction.closedIncomingCollisionTimeFintype exactTimes
    FiniteUndirectedMultigraphIso
      (data.incidence.cCollisionLineGraph reduction.moleculeWellFormed.atomsHaveTwoBottomPorts)
      (alexanderIncomingCollisionGraph ε γ S) := by
  letI := reduction.closedIncomingCollisionTimeFintype exactTimes
  refine
    { vertexEquiv := reduction.lineParticleEquiv admissible
      edgeEquiv := reduction.closedIncomingCollisionAtomEquiv exactTimes
      endpoints_map := ?_ }
  intro atom
  obtain ⟨normal, collision⟩ := alexanderIncomingCollisionPair_spec
    (reduction.closedIncomingCollisionAtomEquiv exactTimes atom)
  rw [alexanderIncomingCollisionGraph_endpoints _ collision]
  have atEvent : CollisionAtPair ε γ (reduction.events.collisionEquiv atom).time
      (alexanderIncomingCollisionPair
        (reduction.closedIncomingCollisionAtomEquiv exactTimes atom)).1.1
      (alexanderIncomingCollisionPair
        (reduction.closedIncomingCollisionAtomEquiv exactTimes atom)).1.2 normal := by
    simpa only [reduction.closedIncomingCollisionAtomEquiv_time,
      reduction.collision_eventTime] using collision
  exact (reduction.lineEndpoints_map_lineParticle atom atEvent).symm

/-- The graph vertex map is the already proved physical line owner. -/
theorem closedIncomingCollisionGraphIso_vertex
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (line : data.incidence.Line) :
    letI := reduction.closedIncomingCollisionTimeFintype exactTimes
    (reduction.closedIncomingCollisionGraphIso admissible exactTimes).vertexEquiv line =
      reduction.lineParticle line := by
  letI := reduction.closedIncomingCollisionTimeFintype exactTimes
  rfl

/-- The graph edge map keeps the literal source event time. -/
theorem closedIncomingCollisionGraphIso_eventTime
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (atom : data.incidence.CollisionAtom) :
    letI := reduction.closedIncomingCollisionTimeFintype exactTimes
    ((reduction.closedIncomingCollisionGraphIso admissible exactTimes).edgeEquiv atom).1 =
      reduction.events.eventTime atom.1 := by
  letI := reduction.closedIncomingCollisionTimeFintype exactTimes
  exact reduction.closedIncomingCollisionAtomEquiv_time exactTimes atom

/-- The literal line identities of a source graph component correspond
bijectively to its actual physical particle identities. -/
def closedIncomingClusterParticleEquiv
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (line : data.incidence.Line) :
    letI := reduction.closedIncomingCollisionTimeFintype exactTimes
    ↥(alexanderClusterParticles
      (data.incidence.cCollisionLineGraph reduction.moleculeWellFormed.atomsHaveTwoBottomPorts)
      line) ≃
    ↥(alexanderClusterParticles (alexanderIncomingCollisionGraph ε γ S)
      (reduction.lineParticle line)) := by
  letI := reduction.closedIncomingCollisionTimeFintype exactTimes
  exact alexanderClusterParticleEquiv
    (reduction.closedIncomingCollisionGraphIso admissible exactTimes) line

/-- The literal collision identities of corresponding components are
equivalent, retaining any event at the closed reduction horizon. -/
def closedIncomingClusterCollisionEquiv
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (line : data.incidence.Line) :
    letI := reduction.closedIncomingCollisionTimeFintype exactTimes
    ↥(alexanderClusterCollisions
      (data.incidence.cCollisionLineGraph reduction.moleculeWellFormed.atomsHaveTwoBottomPorts)
      line) ≃
    ↥(alexanderClusterCollisions (alexanderIncomingCollisionGraph ε γ S)
      (reduction.lineParticle line)) := by
  letI := reduction.closedIncomingCollisionTimeFintype exactTimes
  exact alexanderClusterCollisionEquiv
    (reduction.closedIncomingCollisionGraphIso admissible exactTimes) line

/-- Counts agree as consequences of the genuine particle and collision
fiber equivalences, not as premises used to construct them. -/
theorem closedIncomingCluster_counts
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (line : data.incidence.Line) :
    letI := reduction.closedIncomingCollisionTimeFintype exactTimes
    let source := data.incidence.cCollisionLineGraph
      reduction.moleculeWellFormed.atomsHaveTwoBottomPorts
    let target := alexanderIncomingCollisionGraph ε γ S
    (alexanderClusterParticles source line).card =
        (alexanderClusterParticles target (reduction.lineParticle line)).card ∧
      (alexanderClusterCollisions source line).card =
        (alexanderClusterCollisions target (reduction.lineParticle line)).card := by
  letI := reduction.closedIncomingCollisionTimeFintype exactTimes
  exact ⟨alexanderClusterParticles_card_eq_of_iso
      (reduction.closedIncomingCollisionGraphIso admissible exactTimes) line,
    alexanderClusterCollisions_card_eq_of_iso
      (reduction.closedIncomingCollisionGraphIso admissible exactTimes) line⟩

/-- The source graph's collision Euler excess equals the actual incoming
physical component's excess at the carrier-exact observation. -/
theorem closedIncomingClusterExcess_eq
    (reduction : TopologicalReduction data ε γ τ)
    (admissible : AdmissibleTrajectory ε γ)
    (exactTimes : ∀ t, CollisionAt ε γ t → (t < S ↔ t ≤ reductionHorizon data τ))
    (line : data.incidence.Line) :
    letI := reduction.closedIncomingCollisionTimeFintype exactTimes
    alexanderClusterExcess
        (data.incidence.cCollisionLineGraph reduction.moleculeWellFormed.atomsHaveTwoBottomPorts)
        line =
      alexanderClusterExcess (alexanderIncomingCollisionGraph ε γ S)
        (reduction.lineParticle line) := by
  letI := reduction.closedIncomingCollisionTimeFintype exactTimes
  exact alexanderClusterExcess_eq_of_iso
    (reduction.closedIncomingCollisionGraphIso admissible exactTimes) line

end Boltzmann.Molecule.TopologicalReduction
