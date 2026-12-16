module

public import Boltzmann.HardSphere.PrescribedCollisionEventGraph
public import Boltzmann.Molecule.StrictPrefixCollisionLocality

/-!
# Closed collision-event graphs of equal histories without endpoint collisions

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and Remark 3.9,
printed pages 27--28, and Definition 3.17 with Footnote 6, page 30.
The literal history is closed and its path value at a collision is incoming.
The existing strict-past locality theorem therefore does not by itself
determine an outgoing collision germ at the terminal endpoint.

Here BOTH trajectories explicitly have no collision at that endpoint. This
allows strict-past ordered-pair locality to extend to every time in the
closed history. The resulting equivalence preserves the exact occurrence
time, physical unordered pair, and original `Fin N` vertex. Separate finite
carrier instances are explicit arguments of the graph isomorphism.

No admissibility, positive time, measure, E/T rule, history-reduction oracle,
phase alignment or recollision-rank assertion is added. In particular the
two endpoint exclusions are not inferred from equality of the histories.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

namespace TrajectoryPrefixEquivalent

variable {d N : ℕ} {gamma delta : RawTrajectory d N} {terminal : ℝ≥0}

/-- Actual ordered collisions agree throughout the CLOSED history when
both terminal collision predicates are false. The strict-past case keeps
the original particles and the original oriented normal. -/
theorem collisionAtPair_iff_of_le_of_not_terminalCollision
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (epsilon : ℝ)
    (noGamma : ¬ CollisionAt epsilon gamma terminal)
    (noDelta : ¬ CollisionAt epsilon delta terminal)
    {query : ℝ≥0} (query_le : query ≤ terminal)
    (first second : Fin N) (normal : Velocity d) :
    CollisionAtPair epsilon gamma query first second normal ↔
      CollisionAtPair epsilon delta query first second normal := by
  rcases lt_or_eq_of_le query_le with before | atTerminal
  · exact history.collisionAtPair_iff_of_lt before epsilon first second normal
  · subst query
    constructor
    · intro collision
      exact (noGamma ⟨first, second, normal, collision⟩).elim
    · intro collision
      exact (noDelta ⟨first, second, normal, collision⟩).elim

/-- A literal-time equivalence of the existing CLOSED occurrence carriers.
Terminal zero and empty event sets require no separate convention. -/
def closedCollisionOccurrenceEquiv_of_not_terminalCollision
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (epsilon : ℝ)
    (noGamma : ¬ CollisionAt epsilon gamma terminal)
    (noDelta : ¬ CollisionAt epsilon delta terminal) :
    CollisionOccurrenceOn epsilon gamma terminal ≃
      CollisionOccurrenceOn epsilon delta terminal where
  toFun event := ⟨event.time, event.time_mem_window, by
    obtain ⟨first, second, normal, collision⟩ := event.collisionAt
    exact ⟨first, second, normal,
      (history.collisionAtPair_iff_of_le_of_not_terminalCollision
        epsilon noGamma noDelta event.time_mem_window.2
        first second normal).mp collision⟩⟩
  invFun event := ⟨event.time, event.time_mem_window, by
    obtain ⟨first, second, normal, collision⟩ := event.collisionAt
    exact ⟨first, second, normal,
      (history.collisionAtPair_iff_of_le_of_not_terminalCollision
        epsilon noGamma noDelta event.time_mem_window.2
        first second normal).mpr collision⟩⟩
  left_inv event := by
    apply Subtype.ext
    rfl
  right_inv event := by
    apply Subtype.ext
    rfl

/-- The closed-event equivalence does not relabel or change event times. -/
theorem closedCollisionOccurrenceEquiv_of_not_terminalCollision_time
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (epsilon : ℝ)
    (noGamma : ¬ CollisionAt epsilon gamma terminal)
    (noDelta : ¬ CollisionAt epsilon delta terminal)
    (event : CollisionOccurrenceOn epsilon gamma terminal) :
    (history.closedCollisionOccurrenceEquiv_of_not_terminalCollision
      epsilon noGamma noDelta event).time = event.time := rfl

/-- The closed-event equivalence preserves the intrinsic physical pair,
using genuine pair locality rather than an assumed endpoint square. -/
theorem closedCollisionOccurrenceEquiv_of_not_terminalCollision_particlePair
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (epsilon : ℝ)
    (noGamma : ¬ CollisionAt epsilon gamma terminal)
    (noDelta : ¬ CollisionAt epsilon delta terminal)
    (event : CollisionOccurrenceOn epsilon gamma terminal) :
    (history.closedCollisionOccurrenceEquiv_of_not_terminalCollision
      epsilon noGamma noDelta event).particlePair = event.particlePair := by
  obtain ⟨first, second, normal, collision⟩ := event.collisionAt
  have transported : CollisionAtPair epsilon delta
      (history.closedCollisionOccurrenceEquiv_of_not_terminalCollision
        epsilon noGamma noDelta event).time first second normal :=
    (history.collisionAtPair_iff_of_le_of_not_terminalCollision
      epsilon noGamma noDelta event.time_mem_window.2
      first second normal).mp collision
  rw [(history.closedCollisionOccurrenceEquiv_of_not_terminalCollision
      epsilon noGamma noDelta event).particlePair_eq_of_collisionAtPair transported,
    event.particlePair_eq_of_collisionAtPair collision]

/-- The actual CLOSED event graphs are isomorphic with physical vertices
fixed and the exact occurrence equivalence on edges. Both finite instances
are supplied explicitly; no collision count is used as an edge surrogate. -/
def closedCollisionEventGraphIso_of_not_terminalCollision
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (epsilon : ℝ)
    (noGamma : ¬ CollisionAt epsilon gamma terminal)
    (noDelta : ¬ CollisionAt epsilon delta terminal)
    (sourceFintype : Fintype (CollisionOccurrenceOn epsilon gamma terminal))
    (targetFintype : Fintype (CollisionOccurrenceOn epsilon delta terminal)) :
    @FiniteUndirectedMultigraphIso
      (Fin N) (CollisionOccurrenceOn epsilon gamma terminal)
      (Fin N) (CollisionOccurrenceOn epsilon delta terminal)
      (inferInstance) sourceFintype (inferInstance) targetFintype
      (@closedCollisionEventGraph d N epsilon gamma terminal sourceFintype)
      (@closedCollisionEventGraph d N epsilon delta terminal targetFintype) where
  vertexEquiv := Equiv.refl (Fin N)
  edgeEquiv := history.closedCollisionOccurrenceEquiv_of_not_terminalCollision
    epsilon noGamma noDelta
  endpoints_map := by
    intro event
    have fixed : Sym2.map (Equiv.refl (Fin N)) event.particlePair =
        event.particlePair := congrFun Sym2.map_id event.particlePair
    exact (history.closedCollisionOccurrenceEquiv_of_not_terminalCollision_particlePair
      epsilon noGamma noDelta event).trans fixed.symm

/-- The graph comparison fixes every original physical vertex literally. -/
theorem closedCollisionEventGraphIso_of_not_terminalCollision_vertexEquiv
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (epsilon : ℝ)
    (noGamma : ¬ CollisionAt epsilon gamma terminal)
    (noDelta : ¬ CollisionAt epsilon delta terminal)
    (sourceFintype : Fintype (CollisionOccurrenceOn epsilon gamma terminal))
    (targetFintype : Fintype (CollisionOccurrenceOn epsilon delta terminal)) :
    (history.closedCollisionEventGraphIso_of_not_terminalCollision
      epsilon noGamma noDelta sourceFintype targetFintype).vertexEquiv =
      Equiv.refl (Fin N) := rfl

/-- The graph comparison uses precisely the constructed actual-event map. -/
theorem closedCollisionEventGraphIso_of_not_terminalCollision_edgeEquiv
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (epsilon : ℝ)
    (noGamma : ¬ CollisionAt epsilon gamma terminal)
    (noDelta : ¬ CollisionAt epsilon delta terminal)
    (sourceFintype : Fintype (CollisionOccurrenceOn epsilon gamma terminal))
    (targetFintype : Fintype (CollisionOccurrenceOn epsilon delta terminal)) :
    (history.closedCollisionEventGraphIso_of_not_terminalCollision
      epsilon noGamma noDelta sourceFintype targetFintype).edgeEquiv =
      history.closedCollisionOccurrenceEquiv_of_not_terminalCollision
        epsilon noGamma noDelta := rfl

end TrajectoryPrefixEquivalent

end

end Boltzmann.HardSphere
