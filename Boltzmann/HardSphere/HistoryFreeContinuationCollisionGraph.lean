module

public import Boltzmann.Molecule.HistoryFreeContinuationOccurrences
public import Boltzmann.HardSphere.StrictHistoryCollisionEventGraph

/-!
# Exact physical collision graph of the literal incoming free continuation

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17
with Footnote 6, printed pages 27--30. This is the EXISTING auxiliary
historyFreeContinuation, defined from incoming history values themselves.
It is not substituted for the original governed trajectory.

Its actual CLOSED event carrier is the original trajectory's STRICT event
carrier by the existing literal-time equivalence. Here actual ordered-pair
locality proves that this SAME map preserves intrinsic physical endpoints,
yielding a graph isomorphism that fixes every original particle.

A terminal collision of the original trajectory is allowed; it is absent
only in the distinct auxiliary continuation, as already proved for that
continuation. No original closed-event graph or original gate is thereby
identified with a strict graph. No reduction existence, oracle soundness,
governing compatibility, new event choice or AE assertion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (terminal : ℝ≥0)

/-- The SAME existing time-preserving occurrence map preserves the actual
unordered particle pair, by strict collision locality and physical rigidity. -/
theorem historyFreeContinuationCollisionOccurrenceEquiv_particlePair
    (event : CollisionOccurrenceOn epsilon
      (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal) :
    (historyFreeContinuationCollisionOccurrenceEquiv admissible terminal event).1.particlePair =
      event.particlePair := by
  let mapped := historyFreeContinuationCollisionOccurrenceEquiv admissible terminal event
  have history : TrajectoryPrefixEquivalent terminal
      (historyFreeContinuation (restrictTrajectory gamma terminal)) gamma :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma terminal)
  obtain ⟨first, second, normal, collision⟩ := event.collisionAt
  have earlier : event.time < terminal := mapped.2
  have transported : CollisionAtPair epsilon gamma mapped.1.time first second normal :=
    (history.collisionAtPair_iff_of_lt earlier epsilon first second normal).mp collision
  exact (mapped.1.particlePair_eq_of_collisionAtPair transported).trans
    (event.particlePair_eq_of_collisionAtPair collision).symm

/-- The actual closed graph of the auxiliary free continuation is the
original strict-past graph, with exact event identities and fixed particles.
Both finite instances describe the actual carriers explicitly. -/
def historyFreeContinuationCollisionEventGraphIso
    (continuationFintype : Fintype (CollisionOccurrenceOn epsilon
      (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal))
    (strictFintype : Fintype
      {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal}) :
    @FiniteUndirectedMultigraphIso
      (Fin N) (CollisionOccurrenceOn epsilon
        (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal)
      (Fin N) {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal}
      (inferInstance) continuationFintype (inferInstance) strictFintype
      (@closedCollisionEventGraph d N epsilon
        (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal continuationFintype)
      (@strictCollisionEventGraph d N epsilon gamma terminal strictFintype) where
  vertexEquiv := Equiv.refl (Fin N)
  edgeEquiv := historyFreeContinuationCollisionOccurrenceEquiv admissible terminal
  endpoints_map event :=
    (historyFreeContinuationCollisionOccurrenceEquiv_particlePair
      admissible terminal event).trans (congrFun Sym2.map_id event.particlePair).symm

/-- The original physical vertices are literally fixed. -/
theorem historyFreeContinuationCollisionEventGraphIso_vertexEquiv
    (continuationFintype : Fintype (CollisionOccurrenceOn epsilon
      (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal))
    (strictFintype : Fintype
      {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal}) :
    (historyFreeContinuationCollisionEventGraphIso admissible terminal
      continuationFintype strictFintype).vertexEquiv = Equiv.refl (Fin N) := rfl

/-- The edges use precisely the existing occurrence map, not a
cardinality-selected surrogate or independently chosen relabeling. -/
theorem historyFreeContinuationCollisionEventGraphIso_edgeEquiv
    (continuationFintype : Fintype (CollisionOccurrenceOn epsilon
      (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal))
    (strictFintype : Fintype
      {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal}) :
    (historyFreeContinuationCollisionEventGraphIso admissible terminal
      continuationFintype strictFintype).edgeEquiv =
        historyFreeContinuationCollisionOccurrenceEquiv admissible terminal := rfl

end

end Boltzmann.HardSphere
