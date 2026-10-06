module

public import Boltzmann.HardSphere.AlexanderClusterGraphTransport
public import Boltzmann.HardSphere.AlexanderHistoryCollisionWord
public import Boltzmann.HardSphere.AlexanderBackwardWordExistence

/-!
# The actual incoming collision graph

Vertices are the physical labels `Fin N`. An edge is an actual collision
time strictly before the observation, including time zero when the observation
is positive. Its unordered endpoints are the actual colliding particles.
The graph is independent of the oriented witness chosen for that event.

An actual backward word gives a carrier-exact graph isomorphism by its proved
event equivalence. Neither cardinality nor the cluster bounds identify edges.
Finiteness is an explicit parameter of the generic finite graph; the concrete
truncated-certificate application derives it from the physical collision law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open scoped NNReal

/-- Actual collision times in the strict incoming observation window. -/
abbrev AlexanderIncomingCollisionTime {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (T : ℝ≥0) :=
  {t : ℝ≥0 // CollisionAt ε γ t ∧ t < T}

/-- Canonical label order selects an orientation of the actual physical pair. -/
def alexanderIncomingCollisionPair {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    {T : ℝ≥0} (event : AlexanderIncomingCollisionTime ε γ T) : AlexanderBackwardPair N :=
  event.2.1.exists_alexanderBackwardPair.choose

/-- The selected pair has a genuine oriented normal and the full collision law. -/
theorem alexanderIncomingCollisionPair_spec {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    {T : ℝ≥0} (event : AlexanderIncomingCollisionTime ε γ T) :
    ∃ ω : Boltzmann.Velocity d, CollisionAtPair ε γ event.1
      (alexanderIncomingCollisionPair event).1.1 (alexanderIncomingCollisionPair event).1.2 ω :=
  event.2.1.exists_alexanderBackwardPair.choose_spec

/-- The graph of actual particles and actual incoming collision times. -/
def alexanderIncomingCollisionGraph {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (T : ℝ≥0) [Fintype (AlexanderIncomingCollisionTime ε γ T)] :
    FiniteUndirectedMultigraph (Fin N) (AlexanderIncomingCollisionTime ε γ T) where
  endpoints event := s((alexanderIncomingCollisionPair event).1.1,
    (alexanderIncomingCollisionPair event).1.2)

/-- Any oriented witness gives exactly the same unordered graph endpoints. -/
theorem alexanderIncomingCollisionGraph_endpoints {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} [Fintype (AlexanderIncomingCollisionTime ε γ T)]
    (event : AlexanderIncomingCollisionTime ε γ T) {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ event.1 i j ω) :
    (alexanderIncomingCollisionGraph ε γ T).endpoints event = s(i, j) := by
  obtain ⟨η, selected⟩ := alexanderIncomingCollisionPair_spec event
  change s((alexanderIncomingCollisionPair event).1.1,
    (alexanderIncomingCollisionPair event).1.2) = s(i, j)
  rcases selected.eq_or_swap collision with ⟨first, second⟩ | ⟨first, second⟩
  · rw [first, second]
  · rw [first, second]
    exact Sym2.eq_swap

/-- A physical word gives a genuine graph isomorphism, fixing every particle
label and sending each position to its actual collision time. -/
def ActualBackwardCollisionWord.incomingCollisionGraphIso {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word)
    [Fintype (AlexanderIncomingCollisionTime ε γ T)] :
    FiniteUndirectedMultigraphIso (alexanderCollisionWordGraph word)
      (alexanderIncomingCollisionGraph ε γ T) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := actual.exists_eventEquiv.choose
  endpoints_map := by
    intro k
    obtain ⟨i, j, ω, pair, collision⟩ := actual.exists_eventEquiv.choose_spec k
    rw [alexanderIncomingCollisionGraph_endpoints _ collision, pair]
    rfl

/-- Particle labels are fixed pointwise, rather than merely equinumerous. -/
theorem ActualBackwardCollisionWord.incomingCollisionGraphIso_vertex {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word)
    [Fintype (AlexanderIncomingCollisionTime ε γ T)] (p : Fin N) :
    actual.incomingCollisionGraphIso.vertexEquiv p = p := rfl

/-- The transported event retains an actual oriented collision witness. -/
theorem ActualBackwardCollisionWord.incomingCollisionGraphIso_event {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word)
    [Fintype (AlexanderIncomingCollisionTime ε γ T)] (k : AlexanderCollisionWordEdge word) :
    ∃ (i j : Fin N) (ω : Boltzmann.Velocity d),
      (alexanderCollisionWordGraph word).endpoints k = s(i, j) ∧
        CollisionAtPair ε γ (actual.incomingCollisionGraphIso.edgeEquiv k).1 i j ω :=
  actual.exists_eventEquiv.choose_spec k

/-- The physical time count is a consequence of the actual event equivalence. -/
theorem ActualBackwardCollisionWord.card_incomingCollisionTime {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word)
    [Fintype (AlexanderIncomingCollisionTime ε γ T)] :
    Fintype.card (AlexanderIncomingCollisionTime ε γ T) = word.length := by
  rw [← Fintype.card_congr actual.incomingCollisionGraphIso.edgeEquiv,
    card_alexanderCollisionWordEdge]

end Boltzmann.HardSphere
