module

public import Boltzmann.Molecule.ActualOpenGapHeadTimeMatching
public import Boltzmann.HardSphere.ExtendedReductionOpenGapGate
public import Boltzmann.HardSphere.ExtendedReductionEventUpdateRigidity

/-!
# Exact next-event matching after an actual E-event

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
On the SAME actual successor frontier, a candidate open-gap word must
begin at the next actual event, provided that event is before the query
and genuine strict contact at the current lower endpoint is excluded.
The endpoint exclusion is explicit and has exactly the shape supplied
almost everywhere by the separate uniform-successor theorem.

Actual E-event time injectivity upgrades the supplied weak chronological
schedule to a strict one. The original reduction supplies the next pair's
genuine incoming contact and its preceding open gap. The generic head-time
comparison therefore derives nonemptiness and exact time equality. The
actual E-event update theorem then identifies the complete successor tuple,
including unchanged complementary lines, without an ordered-pair identity.

All clocks, line carriers and frontier readers are the original ones.
No desired time or phase alignment, word length, dimension, extra dynamics,
or absence of contact in an open gap is assumed. The lower-endpoint
exclusion is not inferred from finite event counts or open gaps. This is
one next-event step, not global classification, uniqueness, a selected-flow
measurability claim, or a converse realization theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Every admitted word on the actual successor starts at the NEXT actual
event and produces the SAME following frontier. The lower-endpoint strict
contact exclusion is the sole additional geometric premise. -/
theorem associatedReduction_openGapWord_next_event_of_noLowerContact
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (index : Fin data.incidence.atomCount)
    (nextBound : index.val + 1 < data.incidence.atomCount)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (nextBefore : r.events.eventTime (schedule.atomAt ⟨index.val + 1, nextBound⟩) < query)
    (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}) :
    let nextIndex : Fin data.incidence.atomCount := ⟨index.val + 1, nextBound⟩
    let start := r.absoluteClockAtomTimes (schedule.atomAt index)
    let phases := fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges
        r.moleculeWellFormed.linePathWellFormed presentations
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
    (∀ first second : data.incidence.Line, first ≠ second →
      ¬ (start ∈ definition73IncomingTimes
          ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2) ∧
        ‖(phases first).1 - (phases second).1 +
          start • ((phases first).2 - (phases second).2)‖ = epsilon)) →
    definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
      start ((query : ℝ) + r.realClockOrigin) phases →
    ∃ (head : {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2})
      (tail : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}),
      word = head :: tail ∧
      definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2) =
        r.absoluteClockAtomTimes (schedule.atomAt nextIndex) ∧
      definition73ActualTwoLineCollisionMap epsilon head.1.1 head.1.2 phases =
        (fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            r.moleculeWellFormed.linePathWellFormed presentations
            (index.val + 1 + 1) (Nat.succ_le_of_lt nextBound) line)) := by
  classical
  let nextIndex : Fin data.incidence.atomCount := ⟨index.val + 1, nextBound⟩
  let atom := schedule.atomAt nextIndex
  let presentation := presentations atom
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let start := r.absoluteClockAtomTimes (schedule.atomAt index)
  let event := r.absoluteClockAtomTimes atom
  let phases : Definition73LinePhaseConfiguration d data.incidence := fun line =>
    r.absoluteClockEdgePhase (schedule.definition73ScheduledFrontierEdges
      hpath presentations (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
  change (∀ first second : data.incidence.Line, first ≠ second →
      ¬ (start ∈ definition73IncomingTimes
          ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2) ∧
        ‖(phases first).1 - (phases second).1 +
          start • ((phases first).2 - (phases second).2)‖ = epsilon)) →
    definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
      start ((query : ℝ) + r.realClockOrigin) phases →
    ∃ head tail, word = head :: tail ∧
      definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2) =
        event ∧
      definition73ActualTwoLineCollisionMap epsilon head.1.1 head.1.2 phases =
        (fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges hpath presentations
            (index.val + 1 + 1) (Nat.succ_le_of_lt nextBound) line))
  intro noLower admitted
  have clockInjective : Function.Injective
      (fun other => (r.events.eventTime (schedule.atomAt other) : ℝ)) := by
    intro firstIndex secondIndex equal
    apply schedule.atomAt.injective
    exact certificate.associatedReduction_eventTime_injective r (NNReal.coe_injective equal)
  have strictlyChronological := monotone.strictMono_of_injective clockInjective
  have localOrder : (r.events.eventTime (schedule.atomAt index) : ℝ) <
      (r.events.eventTime atom : ℝ) :=
    strictlyChronological (show index < nextIndex by change index.val < index.val + 1; omega)
  have afterStart : start < event := by
    change (r.events.eventTime (schedule.atomAt index) : ℝ) + r.realClockOrigin <
      (r.events.eventTime atom : ℝ) + r.realClockOrigin
    linarith
  have beforeStop : event < (query : ℝ) + r.realClockOrigin := by
    have localBefore : (r.events.eventTime atom : ℝ) < (query : ℝ) :=
      NNReal.coe_lt_coe.mpr nextBefore
    change (r.events.eventTime atom : ℝ) + r.realClockOrigin < _
    linarith
  have startIn : r.realClockOrigin ≤ start := by
    change r.realClockOrigin ≤
      (r.events.eventTime (schedule.atomAt index) : ℝ) + r.realClockOrigin
    have nonnegative := (r.events.eventTime (schedule.atomAt index)).coe_nonneg
    linarith
  have eventIn : event ≤ (associatedTransportTime data tau : ℝ) + r.realClockOrigin :=
    beforeStop.le.trans (by linarith [NNReal.coe_le_coe.mpr queryIn.2])
  have gap : definition73ActualCollisionOpenGapGate epsilon start event phases := by
    apply certificate.associatedReduction_actualCollisionOpenGapGate
      r schedule presentations monotone (index.val + 1) (Nat.succ_le_of_lt index.isLt)
      start event startIn eventIn
    · intro other atCount
      have same : other = index := Fin.ext (by omega)
      subst other
      exact le_refl _
    · intro other atCount
      have same : other = nextIndex := Fin.ext atCount
      subst other
      exact le_refl _
  have hC : data.incidence.atomKind atom = .C :=
    certificate.associatedReduction_isCMolecule r atom
  let left := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
  let right := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
  have different : left ≠ right := by
    let pair : data.incidence.BottomPortPair atom :=
      ⟨presentation.bottomFirst, presentation.bottomSecond,
        presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
    exact pair.lineOfPortEdge_ne hpath
  have incoming : (phases left, phases right) =
      presentation.incomingPhasePair r.absoluteClockEdgePhase := by
    apply Prod.ext
    · exact congrArg r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations nextIndex
          presentation.bottomFirst presentation.bottomFirst_mem)
    · exact congrArg r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations nextIndex
          presentation.bottomSecond presentation.bottomSecond_mem)
  have strict := r.absoluteClock_incomingTime_of_C presentation hC
  have radius := (r.absoluteClock_separationNorm_and_incomingCoefficient presentation).1
  rw [← incoming] at strict radius
  obtain ⟨head, tail, wordEq, selected⟩ :=
    definition73ActualCollisionWordOpenGapGate_head_time_eq r.epsilon_pos phases
      start event ((query : ℝ) + r.realClockOrigin) afterStart beforeStop
      left right different strict radius gap noLower word admitted
  refine ⟨head, tail, wordEq, selected, ?_⟩
  have member : (phases head.1.1, phases head.1.2) ∈
      definition73StrictIncomingContactDomain epsilon := by
    rw [wordEq] at admitted
    exact admitted.1
  exact certificate.associatedReduction_actualCollisionMap_eq_scheduledPostFrontier
    r schedule presentations monotone nextIndex head.1.1 head.1.2 head.2 member selected

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
