module

public import Boltzmann.HardSphere.PrescribedCollisionEventGraph
public import Boltzmann.Molecule.StrictPrefixCollisionLocality

/-!
# The actual strictly-past physical collision-event graph

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
including Footnote 6, printed pages 27--30. The original closed history
contains a neighborhood of every STRICTLY earlier event, even at time zero
when the terminal time is positive. Its incoming-valued terminal state
alone need not determine the terminal outgoing collision germ.

The graph below therefore uses exactly the EXISTING subtype of closed
collision occurrences whose literal time is less than the terminal time.
Vertices are the original physical `Fin N` labels; endpoints are the
original occurrence's intrinsic unordered particle pair. Equal closed
histories yield an actual graph isomorphism by the existing strict event
equivalence. Parallel event identities and literal event times are retained.

No terminal exclusion, admissibility, dimension, diameter, reduction or
oracle assumption is used. Separate finite instances describe the same
strict carriers, not counted replacements. This does not equate strict and
closed event graphs or assert any terminal event, flow or AE claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

/-- The physical graph on precisely the existing strictly-past event
subtype, with each endpoint pair read from its original closed occurrence. -/
def strictCollisionEventGraph {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {terminal : ℝ≥0}
    [Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}] :
    FiniteUndirectedMultigraph (Fin N)
      {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal} where
  endpoints := fun event => event.1.particlePair

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.TrajectoryPrefixEquivalent

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {d N : ℕ} {gamma delta : RawTrajectory d N} {terminal : ℝ≥0}

/-- The existing strict occurrence map preserves the intrinsic physical
pair, by actual ordered-collision locality and exactly-two-particle rigidity. -/
theorem strictCollisionOccurrenceEquiv_particlePair
    (history : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ)
    (event : {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}) :
    (history.strictCollisionOccurrenceEquiv epsilon event).1.particlePair =
      event.1.particlePair := by
  obtain ⟨first, second, normal, collision⟩ := event.1.collisionAt
  have transported : CollisionAtPair epsilon delta
      (history.strictCollisionOccurrenceEquiv epsilon event).1.time first second normal :=
    (history.collisionAtPair_iff_of_lt event.2 epsilon first second normal).mp collision
  rw [(history.strictCollisionOccurrenceEquiv epsilon event).1.particlePair_eq_of_collisionAtPair
      transported, event.1.particlePair_eq_of_collisionAtPair collision]

/-- Equal closed histories give isomorphic strictly-past event graphs,
with SAME physical vertices and the SAME existing literal-time event map.
Both finite instances are explicit; no terminal collision premise occurs. -/
def strictCollisionEventGraphIso
    (history : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ)
    (sourceFintype : Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal})
    (targetFintype : Fintype {event : CollisionOccurrenceOn epsilon delta terminal //
      event.time < terminal}) :
    @FiniteUndirectedMultigraphIso
      (Fin N) {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal}
      (Fin N) {event : CollisionOccurrenceOn epsilon delta terminal // event.time < terminal}
      (inferInstance) sourceFintype (inferInstance) targetFintype
      (@strictCollisionEventGraph d N epsilon gamma terminal sourceFintype)
      (@strictCollisionEventGraph d N epsilon delta terminal targetFintype) where
  vertexEquiv := Equiv.refl (Fin N)
  edgeEquiv := history.strictCollisionOccurrenceEquiv epsilon
  endpoints_map event := by
    have fixed : Sym2.map (Equiv.refl (Fin N)) event.1.particlePair =
        event.1.particlePair := congrFun Sym2.map_id event.1.particlePair
    exact (history.strictCollisionOccurrenceEquiv_particlePair epsilon event).trans fixed.symm

/-- Every original physical vertex is fixed literally. -/
theorem strictCollisionEventGraphIso_vertexEquiv
    (history : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ)
    (sourceFintype : Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal})
    (targetFintype : Fintype {event : CollisionOccurrenceOn epsilon delta terminal //
      event.time < terminal}) :
    (history.strictCollisionEventGraphIso epsilon sourceFintype targetFintype).vertexEquiv =
      Equiv.refl (Fin N) := rfl

/-- Every graph edge is mapped by the existing actual strict-occurrence
equivalence, not by an equal-cardinality choice. -/
theorem strictCollisionEventGraphIso_edgeEquiv
    (history : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ)
    (sourceFintype : Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal})
    (targetFintype : Fintype {event : CollisionOccurrenceOn epsilon delta terminal //
      event.time < terminal}) :
    (history.strictCollisionEventGraphIso epsilon sourceFintype targetFintype).edgeEquiv =
      history.strictCollisionOccurrenceEquiv epsilon := rfl

/-- The graph edge map preserves its literal original occurrence time. -/
theorem strictCollisionEventGraphIso_edge_time
    (history : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ)
    (sourceFintype : Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal})
    (targetFintype : Fintype {event : CollisionOccurrenceOn epsilon delta terminal //
      event.time < terminal})
    (event : {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}) :
    ((history.strictCollisionEventGraphIso epsilon sourceFintype targetFintype).edgeEquiv event).1.time =
      event.1.time := rfl

end

end Boltzmann.HardSphere.TrajectoryPrefixEquivalent
