module

public import Boltzmann.HardSphere.ClosedStrictCollisionEventGraph
public import Boltzmann.HardSphere.HistoryFreeContinuationCollisionGraph
public import Boltzmann.Combinatorics.MultigraphIsoInsertEdge

/-!
# The actual terminal edge over the literal incoming free continuation

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
including Footnote 6, Definition 4.3, and Proposition 4.5(5), printed pages
27--30 and 35. The original event carrier remains CLOSED: an actual
terminal collision is retained as the single inserted edge.

The auxiliary continuation is the EXISTING historyFreeContinuation of
the original incoming history. Its closed occurrences are exactly the
original strict-past occurrences. Composing that literal event map with
the terminal/strict decomposition gives the original closed graph as
the continuation's closed graph plus the ACTUAL terminal pair. Every
physical particle is fixed; retained events use the existing time map.

Both finite instances are supplied on the actual closed carriers. The
strict-carrier finite instance is derived internally from the actual
continuation equivalence, not requested as an alignment premise.
No regularity, chosen oracle, reduction existence, cluster bound,
selected-flow measurability or equality of governing gates is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {terminal : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma terminal first second normal)
    (originalFintype : Fintype (CollisionOccurrenceOn epsilon gamma terminal))
    (continuationFintype : Fintype (CollisionOccurrenceOn epsilon
      (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal))

/-- The actual closed graph is the literal incoming continuation's closed
graph with the actual terminal collision inserted, retaining every event. -/
def closedCollisionEventGraphIsoInsertFreeContinuation :
    letI := originalFintype
    letI := continuationFintype
    FiniteUndirectedMultigraphIso
      (@closedCollisionEventGraph d N epsilon gamma terminal originalFintype)
      ((@closedCollisionEventGraph d N epsilon
        (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal
        continuationFintype).insertEdge first second) := by
  letI := originalFintype
  letI := continuationFintype
  let strictFintype : Fintype
      {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal} :=
    Fintype.ofEquiv (CollisionOccurrenceOn epsilon
      (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal)
      (historyFreeContinuationCollisionOccurrenceEquiv admissible terminal)
  let continuation := historyFreeContinuationCollisionEventGraphIso
    admissible terminal continuationFintype strictFintype
  exact (closedCollisionEventGraphIsoInsertStrict_of_terminalCollision
    collision originalFintype strictFintype).trans
    (continuation.symm.insertEdge_fixedVertices (by rfl) first second)

/-- Every original physical particle is literally fixed. -/
theorem closedCollisionEventGraphIsoInsertFreeContinuation_vertexEquiv :
    (closedCollisionEventGraphIsoInsertFreeContinuation admissible collision
      originalFintype continuationFintype).vertexEquiv = Equiv.refl (Fin N) := rfl

/-- The SAME terminal/strict occurrence decomposition is followed by the
inverse of the existing time-preserving free-continuation map. The inserted
terminal edge stays `none`; all strictly earlier edges remain under `some`. -/
theorem closedCollisionEventGraphIsoInsertFreeContinuation_edgeEquiv :
    (closedCollisionEventGraphIsoInsertFreeContinuation admissible collision
      originalFintype continuationFintype).edgeEquiv =
      (closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision
        ⟨first, second, normal, collision⟩).trans
        (Equiv.optionCongr
          (historyFreeContinuationCollisionOccurrenceEquiv admissible terminal).symm) := rfl

end

end Boltzmann.HardSphere
