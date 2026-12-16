module

public import Boltzmann.Molecule.ActualCollisionOutgoingContactExclusion
public import Boltzmann.HardSphere.ExtendedReductionSuccessorPositionReader
public import Boltzmann.HardSphere.ExtendedReductionEventUpdateRigidity

/-!
# No strict contact at an actual E-successor's own lower endpoint

Locked source: arXiv:2408.07818v3, equations (1.14)/(7.3), Definitions
3.7--3.8 and 4.1, Remark 4.2 and Appendix A, printed pages 6, 27--28,
35, 64 and 186--188. At one actual E-event, assume the literal physical
third-line contact exclusion proved almost everywhere by the separate
uniform-event result. Then EVERY distinct original pair on the actual
successor frontier fails the genuine strict incoming radius condition at
THAT SAME absolute event clock.

The three cases use different exact facts. The active pair is strictly
outgoing after the genuine collision, in either orientation. A pair sharing
one active line is excluded by its radius equation, actual successor-position
continuity, and the explicit physical third-contact premise. A disjoint pair
has unchanged whole phases, so a strict contact would give a different
incoming physical pre-collisional pair at the same E-event, contradicting
the derived pair rigidity. The full successor is identified by its actual
two-line update; its whole phase is NEVER equated to the incoming event.

No third-contact exclusion is inferred from finite collision counts or
open gaps. The statement is pointwise conditional, with no dimension,
selected-flow measurability, independence or genericity premise. The actual
reduction supplies positive epsilon. This proves one successor-endpoint
constraint, not global separation, recursive branch classification or a
converse E-realization theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Physical third-contact exclusion at this SAME actual event implies
absence of a genuine strict incoming contact on ANY distinct successor
pair at the event clock. All original labels and phase readers are derived. -/
theorem associatedReduction_scheduledPostFrontier_no_strictContact_at_event
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (index : Fin data.incidence.atomCount) :
    let atom := schedule.atomAt index
    let presentation := presentations atom
    let left := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
    let right := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
    let next := fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges
        r.moleculeWellFormed.linePathWellFormed presentations
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
    (∀ (third : data.incidence.Line) (chooseFirst : Bool), left ≠ third → right ≠ third →
      dist (certificate.trajectory (r.events.eventTime atom) (r.lineParticleEquiv third)).1
        (certificate.trajectory (r.events.eventTime atom)
          (r.lineParticleEquiv (if chooseFirst then left else right))).1 ≠ epsilon) →
    ∀ (first second : data.incidence.Line), first ≠ second →
      ¬ (r.absoluteClockAtomTimes atom ∈ definition73IncomingTimes
          ((next first).1 - (next second).1) ((next first).2 - (next second).2) ∧
        ‖(next first).1 - (next second).1 +
          r.absoluteClockAtomTimes atom • ((next first).2 - (next second).2)‖ = epsilon) := by
  classical
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let time := r.events.eventTime atom
  let clock := r.absoluteClockAtomTimes atom
  let left := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
  let right := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
  let previous : Definition73LinePhaseConfiguration d data.incidence := fun line =>
    r.absoluteClockEdgePhase (schedule.definition73ScheduledFrontierEdges
      hpath presentations index.val (Nat.le_of_lt index.isLt) line)
  let next : Definition73LinePhaseConfiguration d data.incidence := fun line =>
    r.absoluteClockEdgePhase (schedule.definition73ScheduledFrontierEdges
      hpath presentations (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
  change (∀ (third : data.incidence.Line) (chooseFirst : Bool), left ≠ third → right ≠ third →
      dist (certificate.trajectory time (r.lineParticleEquiv third)).1
        (certificate.trajectory time
          (r.lineParticleEquiv (if chooseFirst then left else right))).1 ≠ epsilon) →
    ∀ (first second : data.incidence.Line), first ≠ second →
      ¬ (clock ∈ definition73IncomingTimes
          ((next first).1 - (next second).1) ((next first).2 - (next second).2) ∧
        ‖(next first).1 - (next second).1 +
          clock • ((next first).2 - (next second).2)‖ = epsilon)
  intro noThird
  have originalDifferent : left ≠ right := by
    let pair : data.incidence.BottomPortPair atom :=
      ⟨presentation.bottomFirst, presentation.bottomSecond,
        presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
    exact pair.lineOfPortEdge_ne hpath
  have hC : data.incidence.atomKind atom = .C :=
    certificate.associatedReduction_isCMolecule r atom
  have incoming : (previous left, previous right) =
      presentation.incomingPhasePair r.absoluteClockEdgePhase := by
    apply Prod.ext
    · exact congrArg r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
          presentation.bottomFirst presentation.bottomFirst_mem)
    · exact congrArg r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
          presentation.bottomSecond presentation.bottomSecond_mem)
  have strict := r.absoluteClock_incomingTime_of_C presentation hC
  have radius := (r.absoluteClock_separationNorm_and_incomingCoefficient presentation).1
  rw [← incoming] at strict radius
  have member : (previous left, previous right) ∈
      definition73StrictIncomingContactDomain epsilon := ⟨clock, strict, radius⟩
  have selected : definition73ActualCollisionContactTime epsilon
      (previous left, previous right) = clock :=
    definition73ActualCollisionContactTime_eq_of_contact epsilon
      (previous left, previous right) strict radius
  have nextEq : next = definition73ActualTwoLineCollisionMap epsilon left right previous :=
    (certificate.associatedReduction_actualCollisionMap_eq_scheduledPostFrontier
      r schedule presentations monotone index left right originalDifferent member selected).symm
  let outgoing := definition73ActualCollisionMap epsilon (previous left, previous right)
  have nextLeft : next left = outgoing.1 := by
    rw [nextEq]
    change Function.update (Function.update previous left outgoing.1) right outgoing.2 left = _
    rw [Function.update_of_ne originalDifferent, Function.update_self]
  have nextRight : next right = outgoing.2 := by
    rw [nextEq]
    change Function.update (Function.update previous left outgoing.1) right outgoing.2 right = _
    rw [Function.update_self]
  have activeExcluded : clock ∉ definition73IncomingTimes
      ((next left).1 - (next right).1) ((next left).2 - (next right).2) := by
    rw [nextLeft, nextRight]
    have excluded := definition73ActualCollisionMap_contactTime_not_mem_outgoingIncomingTimes
      r.epsilon_pos (previous left, previous right) member
    change definition73ActualCollisionContactTime epsilon (previous left, previous right) ∉
      definition73IncomingTimes (outgoing.1.1 - outgoing.2.1)
        (outgoing.1.2 - outgoing.2.2) at excluded
    rw [selected] at excluded
    exact excluded
  have swappedExcluded : clock ∉ definition73IncomingTimes
      ((next right).1 - (next left).1) ((next right).2 - (next left).2) := by
    rw [show (next right).1 - (next left).1 = -((next left).1 - (next right).1) by abel,
      show (next right).2 - (next left).2 = -((next left).2 - (next right).2) by abel,
      definition73IncomingTimes_neg_neg]
    exact activeExcluded
  have unchanged (line : data.incidence.Line) (notLeft : line ≠ left) (notRight : line ≠ right) :
      next line = previous line := by
    rw [nextEq]
    change Function.update (Function.update previous left outgoing.1) right outgoing.2 line = _
    rw [Function.update_of_ne notRight, Function.update_of_ne notLeft]
  have positionReader (line : data.incidence.Line) :
      (Kinetic.freeTransport clock (next line)).1 =
        (certificate.trajectory time (r.lineParticleEquiv line)).1 :=
    certificate.associatedReduction_scheduledPostFrontier_position_eq_event
      r schedule presentations monotone index line
  intro first second different contact
  have physicalDistance : dist
      (certificate.trajectory time (r.lineParticleEquiv first)).1
      (certificate.trajectory time (r.lineParticleEquiv second)).1 = epsilon := by
    rw [← positionReader first, ← positionReader second, dist_eq_norm]
    have separation : (Kinetic.freeTransport clock (next first)).1 -
        (Kinetic.freeTransport clock (next second)).1 =
        (next first).1 - (next second).1 + clock • ((next first).2 - (next second).2) := by
      dsimp only [Kinetic.freeTransport]
      module
    rw [separation]
    exact contact.2
  by_cases firstLeft : first = left
  · subst first
    by_cases secondRight : second = right
    · subst second
      exact activeExcluded contact.1
    · have excluded : dist (certificate.trajectory time (r.lineParticleEquiv second)).1
          (certificate.trajectory time (r.lineParticleEquiv left)).1 ≠ epsilon :=
        noThird second true different (Ne.symm secondRight)
      exact excluded ((dist_comm _ _).trans physicalDistance)
  by_cases firstRight : first = right
  · subst first
    by_cases secondLeft : second = left
    · subst second
      exact swappedExcluded contact.1
    · have excluded : dist (certificate.trajectory time (r.lineParticleEquiv second)).1
          (certificate.trajectory time (r.lineParticleEquiv right)).1 ≠ epsilon :=
        noThird second false (Ne.symm secondLeft) different
      exact excluded ((dist_comm _ _).trans physicalDistance)
  by_cases secondLeft : second = left
  · subst second
    have excluded : dist (certificate.trajectory time (r.lineParticleEquiv first)).1
        (certificate.trajectory time (r.lineParticleEquiv left)).1 ≠ epsilon :=
      noThird first true (Ne.symm firstLeft) (Ne.symm firstRight)
    exact excluded physicalDistance
  by_cases secondRight : second = right
  · subst second
    have excluded : dist (certificate.trajectory time (r.lineParticleEquiv first)).1
        (certificate.trajectory time (r.lineParticleEquiv right)).1 ≠ epsilon :=
      noThird first false (Ne.symm firstLeft) (Ne.symm firstRight)
    exact excluded physicalDistance
  have previousContact : clock ∈ definition73IncomingTimes
      ((previous first).1 - (previous second).1) ((previous first).2 - (previous second).2) ∧
      ‖(previous first).1 - (previous second).1 +
        clock • ((previous first).2 - (previous second).2)‖ = epsilon := by
    simpa only [unchanged first firstLeft firstRight, unchanged second secondLeft secondRight]
      using contact
  have clockInjective : Function.Injective
      (fun other => (r.events.eventTime (schedule.atomAt other) : ℝ)) := by
    intro firstIndex secondIndex equal
    apply schedule.atomAt.injective
    exact certificate.associatedReduction_eventTime_injective r (NNReal.coe_injective equal)
  have strictlyChronological := monotone.strictMono_of_injective clockInjective
  have cut : ∀ other, (schedule.indexOf other).val < index.val ↔
      (r.events.eventTime other : ℝ) < (time : ℝ) := by
    intro other
    change schedule.indexOf other < index ↔
      (r.events.eventTime other : ℝ) < (r.events.eventTime (schedule.atomAt index) : ℝ)
    simpa only [schedule.atomAt_indexOf] using
      (strictlyChronological.lt_iff_lt
        (a := schedule.indexOf other) (b := index)).symm
  have window : time ∈ associatedReductionTimeWindow data tau := by
    change r.events.eventTime atom ∈ associatedReductionTimeWindow data tau
    rw [r.events.collision_time ⟨atom, hC⟩]
    exact (r.events.collisionEquiv ⟨atom, hC⟩).time_mem_window
  have physical := r.precollisionalAt_scheduledFrontier_of_strictContact
    schedule presentations index.val (Nat.le_of_lt index.isLt) time window cut
    first second different previousContact.1 previousContact.2
  rcases certificate.associatedReduction_precollisional_lines_eq_or_swap
      r presentation physical with same | swapped
  · exact firstLeft same.1
  · exact firstRight swapped.1

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
