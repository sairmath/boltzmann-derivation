module

public import Boltzmann.HardSphere.CanonicalModifiedCollisionWord

/-!
# Genuine incoming and outgoing phases at each original collision

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.9 and
3.15--3.17, Definition 4.3 and Appendix A, printed pages 27--30,
35 and 186--188. The incoming phase is the literal inverse-clock
chart of the actual trajectory at the SAME sorted event. Its actual
two-line branch supplies the outgoing phase, with source membership,
selected time and full right limit derived rather than assumed.

Adjacent-event and terminal-gap readers propagate these exact phases
through every original particle coordinate. The first incoming phase
is the actual initial configuration, including an event at time zero.
Query-time collisions are not executed: terminal values remain incoming.
This supplies local geometric data for a future converse construction;
it is not a molecule, layer assignment, global maximal-piece equivalence,
flow partition, or measurable selection of event codes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Filter Set Boltzmann.Molecule
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
  {initial : Configuration d M.lineCount} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (labels : NormalizedLineLabeling M)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- The actual incoming event configuration in the original line chart,
with the literal event clock removed. -/
def strictPastIncomingLinePhases
    (index : Fin regular.strictPastCollisionCount) :
    Definition73LinePhaseConfiguration d M :=
  definition73PhysicalLineClockMeasurableEquiv labels
    (regular.strictPastCollisionTime index : ℝ)
    (certificate.trajectory (regular.strictPastCollisionTime index))

/-- The outgoing phase is the genuine branch update for the SAME event's
specified ordered pair, not another state satisfying an abstract relation. -/
def strictPastOutgoingLinePhases
    (index : Fin regular.strictPastCollisionCount) :
    Definition73LinePhaseConfiguration d M :=
  let pair := regular.strictPastCollisionLinePair labels index
  definition73ActualCollisionBranch certificate.diameter_positive
    pair.1.1 pair.1.2 pair.2
    (certificate.strictPastIncomingLinePhases labels regular index)

/-- The incoming reader follows exactly from inverse free transport. -/
theorem strictPastIncomingLinePhases_reader
    (index : Fin regular.strictPastCollisionCount) (line : M.Line) :
    certificate.trajectory (regular.strictPastCollisionTime index) (labels line) =
      Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ)
        (certificate.strictPastIncomingLinePhases labels regular index line) := by
  rw [strictPastIncomingLinePhases, definition73PhysicalLineClockMeasurableEquiv_apply,
    ← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]

/-- No affine-reader premise remains: actual source membership, literal
selector time and the full outgoing limit are all derived at this event. -/
theorem strictPastLinePhases_actualUpdate
    (index : Fin regular.strictPastCollisionCount) :
    let pair := regular.strictPastCollisionLinePair labels index
    let incoming := certificate.strictPastIncomingLinePhases labels regular index
    incoming ∈ (definition73ActualCollisionBranch certificate.diameter_positive
        pair.1.1 pair.1.2 pair.2).source ∧
      definition73ActualCollisionContactTime epsilon
        (incoming pair.1.1, incoming pair.1.2) =
        (regular.strictPastCollisionTime index : ℝ) ∧
      Tendsto certificate.trajectory
        (𝓝[Ioi (regular.strictPastCollisionTime index)] (regular.strictPastCollisionTime index))
        (𝓝 (fun particle => Kinetic.freeTransport
          (regular.strictPastCollisionTime index : ℝ)
          (certificate.strictPastOutgoingLinePhases labels regular index
            (labels.symm particle)))) :=
  certificate.actualCanonicalEvent_fullUpdate labels regular index
    (certificate.strictPastIncomingLinePhases labels regular index)
    (certificate.strictPastIncomingLinePhases_reader labels regular index)

private theorem outgoing_phase_reader
    {a b : ℝ≥0}
    (phases : Definition73LinePhaseConfiguration d M)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (outgoing : Tendsto certificate.trajectory (𝓝[Ioi a] a)
      (𝓝 (fun particle => Kinetic.freeTransport (a : ℝ)
        (phases (labels.symm particle)))))
    {time : ℝ≥0} (inside : time ∈ Ioc a b) (line : M.Line) :
    certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ) (phases line) := by
  rw [certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
    interval outgoing inside]
  simp only [labels.symm_apply_apply, ← Kinetic.freeTransport_add, sub_add_cancel]

/-- Every original coordinate follows this exact outgoing phase until
and INCLUDING the next event's incoming endpoint. -/
theorem strictPastOutgoingLinePhases_adjacent_reader
    (first second : Fin regular.strictPastCollisionCount)
    (adjacent : first.val + 1 = second.val)
    {time : ℝ≥0}
    (inside : time ∈ Ioc (regular.strictPastCollisionTime first)
      (regular.strictPastCollisionTime second)) (line : M.Line) :
    certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ)
        (certificate.strictPastOutgoingLinePhases labels regular first line) :=
  outgoing_phase_reader certificate labels _
    (regular.collisionFreeInterval_strictPast_adjacent first second adjacent)
    (certificate.strictPastLinePhases_actualUpdate labels regular first).2.2 inside line

/-- The previous actual outgoing phase equals the next actual incoming
phase as a FULL configuration, with no phase-alignment assumption. -/
theorem strictPastOutgoingLinePhases_eq_nextIncoming
    (first second : Fin regular.strictPastCollisionCount)
    (adjacent : first.val + 1 = second.val) :
    certificate.strictPastOutgoingLinePhases labels regular first =
      certificate.strictPastIncomingLinePhases labels regular second := by
  funext line
  have interval := regular.collisionFreeInterval_strictPast_adjacent first second adjacent
  have reader := certificate.strictPastOutgoingLinePhases_adjacent_reader
    labels regular first second adjacent ⟨interval.1, le_rfl⟩ line
  rw [strictPastIncomingLinePhases, definition73PhysicalLineClockMeasurableEquiv_apply,
    reader, ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]

/-- The last outgoing phase reaches the original incoming query value,
even when the query itself is another genuine collision. -/
theorem strictPastOutgoingLinePhases_terminal_reader
    (last : Fin regular.strictPastCollisionCount)
    (isLast : last.val + 1 = regular.strictPastCollisionCount)
    {time : ℝ≥0}
    (inside : time ∈ Ioc (regular.strictPastCollisionTime last) query)
    (line : M.Line) :
    certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ)
        (certificate.strictPastOutgoingLinePhases labels regular last line) :=
  outgoing_phase_reader certificate labels _
    (regular.collisionFreeInterval_strictPast_terminal last isLast)
    (certificate.strictPastLinePhases_actualUpdate labels regular last).2.2 inside line

/-- The final phase equals the actual inverse-clock query configuration,
not an assumed terminal trace or an outgoing query-time collision update. -/
theorem strictPastOutgoingLinePhases_eq_queryChart
    (last : Fin regular.strictPastCollisionCount)
    (isLast : last.val + 1 = regular.strictPastCollisionCount) :
    certificate.strictPastOutgoingLinePhases labels regular last =
      definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
        (certificate.trajectory query) := by
  funext line
  have reader := certificate.strictPastOutgoingLinePhases_terminal_reader
    labels regular last isLast ⟨(regular.strictPastCollisionTime_spec last).2, le_rfl⟩ line
  rw [definition73PhysicalLineClockMeasurableEquiv_apply, reader,
    ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]

/-- The first genuine incoming event phase is the actual initial phase.
An initial collision is handled directly, not excluded by a genericity
assumption or identified with its outgoing right limit. -/
theorem strictPastIncomingLinePhases_first_eq_initial
    (first : Fin regular.strictPastCollisionCount) (isFirst : first.val = 0) :
    certificate.strictPastIncomingLinePhases labels regular first =
      (fun line => initial (labels line)) := by
  by_cases atZero : regular.strictPastCollisionTime first = 0
  · funext line
    simp only [strictPastIncomingLinePhases, definition73PhysicalLineClockMeasurableEquiv_apply,
      atZero, NNReal.coe_zero, neg_zero, certificate.initial, Kinetic.freeTransport_zero]
  have positive : 0 < regular.strictPastCollisionTime first :=
    lt_of_le_of_ne zero_le (Ne.symm atZero)
  have noCollision : ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory 0 := by
    intro collision
    obtain ⟨index, timeEq⟩ := regular.exists_strictPastCollisionTime_iff.mpr
      ⟨collision, positive.trans (regular.strictPastCollisionTime_spec first).2⟩
    have lower := regular.strictMono_strictPastCollisionTime.monotone
      (show first ≤ index by
        change first.val ≤ index.val
        omega)
    rw [timeEq] at lower
    exact (not_lt_of_ge lower) positive
  have outgoing : Tendsto certificate.trajectory (𝓝[Ioi 0] 0)
      (𝓝 (fun particle => Kinetic.freeTransport (0 : ℝ)
        (initial (labels (labels.symm particle))))) := by
    have continuous := certificate.admissible.continuousAt_of_not_collisionAt noCollision
    simpa only [Kinetic.freeTransport_zero, labels.apply_symm_apply, certificate.initial] using
      continuous.continuousWithinAt.tendsto (s := Ioi 0)
  have interval := regular.collisionFreeInterval_strictPast_initial first isFirst positive
  have reader := outgoing_phase_reader certificate labels (fun line => initial (labels line))
    interval outgoing (time := regular.strictPastCollisionTime first) ⟨positive, le_rfl⟩
  funext line
  rw [strictPastIncomingLinePhases, definition73PhysicalLineClockMeasurableEquiv_apply,
    reader line, ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
