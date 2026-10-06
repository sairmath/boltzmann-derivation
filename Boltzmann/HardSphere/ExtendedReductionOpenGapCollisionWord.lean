module

public import Boltzmann.Molecule.ActualCollisionWordOpenGapGate
public import Boltzmann.HardSphere.ExtendedReductionOpenGapGate
public import Boltzmann.Molecule.AssociatedReductionChronologicalCollisionWord

/-!
# Actual E-reductions supply bounded collision words with genuine open gaps

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
An EXISTING E-certificate and an actual associated reduction of its SAME
trajectory supply a word in the literal actual-contact open-gap gate.
Every original atom is C, as already proved from the E governing rule.
The suffix induction constructs each genuine contact on the CURRENT full
line tuple and derives its preceding open-gap exclusion from the actual
trajectory. The empty suffix derives the final open-gap exclusion as well.

The original weak chronological schedule, its exact strict-past cut and
all neighboring-time bounds are constructed, not additional hypotheses.
The physical reader uses the SAME actual line-label bijection and absolute
clock at the initial configuration and at the original closed-window query.
Atoms at the query remain incoming and are excluded from the visited word.
The word length is bounded by the ORIGINAL atom count, including the empty
carrier and zero-length prefix.

Only strict incoming radius contacts in OPEN gaps are excluded. The result
is one-way coverage by the existing measurable gated branches; it does not
identify endpoint or grazing behavior, prove a converse E governing rule,
construct a trajectory, or establish branch disjointness, selected-flow
measurability, an E/O comparison, or the full Appendix A integral law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Classical Set Boltzmann.Molecule
open scoped NNReal

noncomputable section

private theorem scheduledSuffix_boundedOpenGapCollisionWord
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (stop : ℝ)
    (stopIn : stop ≤ (associatedTransportTime data tau : ℝ) + r.realClockOrigin)
    (endCount : ℕ) (endBound : endCount ≤ data.incidence.atomCount)
    (upper : ∀ index : Fin data.incidence.atomCount, index.val < endCount →
      r.absoluteClockAtomTimes (schedule.atomAt index) < stop)
    (terminalNext : ∀ index : Fin data.incidence.atomCount, index.val = endCount →
      stop ≤ r.absoluteClockAtomTimes (schedule.atomAt index))
    (remaining : ℕ) :
    ∀ (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
      (_finish : count + remaining = endCount) (start : ℝ)
      (_startIn : r.realClockOrigin ≤ start)
      (_previousBound : ∀ index : Fin data.incidence.atomCount, index.val + 1 = count →
        r.absoluteClockAtomTimes (schedule.atomAt index) ≤ start)
      (_lower : ∀ index : Fin data.incidence.atomCount, count ≤ index.val →
        start ≤ r.absoluteClockAtomTimes (schedule.atomAt index)),
      ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
        word.length ≤ remaining ∧
        definition73ActualCollisionWordOpenGapGate r.epsilon_pos word start stop
          (fun line => r.absoluteClockEdgePhase
            (schedule.definition73ScheduledFrontierEdges
              r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) ∧
        (fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            r.moleculeWellFormed.linePathWellFormed presentations endCount endBound line)) =
          definition73ActualCollisionWordBranch r.epsilon_pos word
            (fun line => r.absoluteClockEdgePhase
              (schedule.definition73ScheduledFrontierEdges
                r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) := by
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let state (count : ℕ) (bounded : count ≤ data.incidence.atomCount) :
      Definition73LinePhaseConfiguration d data.incidence := fun line =>
    r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges hpath presentations count bounded line)
  have absoluteMonotone :
      Monotone (fun index => r.absoluteClockAtomTimes (schedule.atomAt index)) := by
    intro first second before
    exact add_le_add (monotone before) (le_refl r.realClockOrigin)
  induction remaining with
  | zero =>
      intro count hcount finish start startIn previousBound _lower
      have countEq : count = endCount := by omega
      subst count
      refine ⟨[], Nat.le_refl 0, ?_, rfl⟩
      exact certificate.associatedReduction_actualCollisionOpenGapGate
        r schedule presentations monotone endCount endBound start stop
        startIn stopIn previousBound terminalNext
  | succ remaining ih =>
      intro count hcount finish start startIn previousBound lower
      have countBefore : count < endCount := by omega
      have nextBound : count + 1 ≤ data.incidence.atomCount := by omega
      have nextFinish : (count + 1) + remaining = endCount := by omega
      let index : Fin data.incidence.atomCount :=
        ⟨count, Nat.lt_of_lt_of_le countBefore endBound⟩
      let presentation := presentations (schedule.atomAt index)
      let first := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
      let second := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
      let previous := state count hcount
      let next := state (count + 1) nextBound
      have different : first ≠ second := by
        let pair : data.incidence.BottomPortPair (schedule.atomAt index) :=
          ⟨presentation.bottomFirst, presentation.bottomSecond,
            presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
        exact pair.lineOfPortEdge_ne hpath
      have incoming : (previous first, previous second) =
          presentation.incomingPhasePair r.absoluteClockEdgePhase := by
        apply Prod.ext
        · exact congrArg r.absoluteClockEdgePhase
            (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
              presentation.bottomFirst presentation.bottomFirst_mem)
        · exact congrArg r.absoluteClockEdgePhase
            (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
              presentation.bottomSecond presentation.bottomSecond_mem)
      have update : next = Function.update
          (Function.update previous first
            (presentation.outgoingPhasePair r.absoluteClockEdgePhase).1)
          second (presentation.outgoingPhasePair r.absoluteClockEdgePhase).2 := by
        change r.absoluteClockEdgePhase ∘
          (schedule.definition73ScheduledFrontierEdges hpath presentations (count + 1) nextBound) =
            Function.update
              (Function.update
                (r.absoluteClockEdgePhase ∘
                  schedule.definition73ScheduledFrontierEdges hpath presentations count hcount)
                first (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topFirst)))
              second (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topSecond))
        rw [schedule.definition73ScheduledFrontierEdges_succ,
          Function.comp_update, Function.comp_update]
      have kind : data.incidence.atomKind (schedule.atomAt index) = .C :=
        certificate.associatedReduction_isCMolecule r (schedule.atomAt index)
      have strict := r.absoluteClock_incomingTime_of_C presentation kind
      have contact := (r.absoluteClock_separationNorm_and_incomingCoefficient presentation).1
      have serial : presentation.outgoingPhasePair r.absoluteClockEdgePhase =
          definition73SerialOutput .C epsilon
            (r.absoluteClockAtomTimes (schedule.atomAt index),
              (previous first, previous second)) := by
        rw [incoming]
        simpa only [kind,
          RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
          RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair] using
            r.absoluteClockEdgePhase_topPair_eq_serialOutput presentation
      rw [← incoming] at strict contact
      have selectedTime : definition73ActualCollisionContactTime epsilon
          (previous first, previous second) =
            r.absoluteClockAtomTimes (schedule.atomAt index) :=
        definition73ActualCollisionContactTime_eq_of_contact epsilon
          (previous first, previous second) strict contact
      have current : next =
          definition73ActualCollisionBranch r.epsilon_pos first second different previous := by
        change next = definition73ActualTwoLineCollisionMap epsilon first second previous
        unfold definition73ActualTwoLineCollisionMap
        rw [definition73ActualCollisionMap_eq_serialOutput epsilon
          (previous first, previous second) strict contact]
        rw [update, serial]
      have nextAtCurrent : ∀ later : Fin data.incidence.atomCount, later.val = count →
          r.absoluteClockAtomTimes (schedule.atomAt index) ≤
            r.absoluteClockAtomTimes (schedule.atomAt later) := by
        intro later atCount
        have same : later = index := Fin.ext atCount
        simpa only [same] using
          (le_refl (r.absoluteClockAtomTimes (schedule.atomAt index)))
      have gap : definition73ActualCollisionOpenGapGate epsilon start
          (r.absoluteClockAtomTimes (schedule.atomAt index)) previous :=
        certificate.associatedReduction_actualCollisionOpenGapGate
          r schedule presentations monotone count hcount start
          (r.absoluteClockAtomTimes (schedule.atomAt index)) startIn
          ((upper index countBefore).le.trans stopIn) previousBound nextAtCurrent
      have tailStartIn : r.realClockOrigin ≤
          r.absoluteClockAtomTimes (schedule.atomAt index) :=
        le_add_of_nonneg_left (r.events.eventTime (schedule.atomAt index)).coe_nonneg
      have tailPrevious : ∀ earlier : Fin data.incidence.atomCount,
          earlier.val + 1 = count + 1 →
            r.absoluteClockAtomTimes (schedule.atomAt earlier) ≤
              r.absoluteClockAtomTimes (schedule.atomAt index) := by
        intro earlier atCount
        have same : earlier = index := Fin.ext (Nat.add_right_cancel atCount)
        simpa only [same] using
          (le_refl (r.absoluteClockAtomTimes (schedule.atomAt index)))
      have tailLower : ∀ later : Fin data.incidence.atomCount, count + 1 ≤ later.val →
          r.absoluteClockAtomTimes (schedule.atomAt index) ≤
            r.absoluteClockAtomTimes (schedule.atomAt later) := by
        intro later laterBound
        apply absoluteMonotone
        change count ≤ later.val
        omega
      obtain ⟨word, lengthBound, gate, reader⟩ :=
        ih (count + 1) nextBound nextFinish
          (r.absoluteClockAtomTimes (schedule.atomAt index)) tailStartIn tailPrevious tailLower
      change definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
        (r.absoluteClockAtomTimes (schedule.atomAt index)) stop next at gate
      change state endCount endBound =
        definition73ActualCollisionWordBranch r.epsilon_pos word next at reader
      let pair : {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2} :=
        ⟨(first, second), different⟩
      refine ⟨pair :: word, Nat.succ_le_succ lengthBound, ?_, ?_⟩
      · change previous ∈
            (definition73ActualCollisionBranch r.epsilon_pos first second different).source ∧
          start ≤ definition73ActualCollisionContactTime epsilon (previous first, previous second) ∧
          definition73ActualCollisionContactTime epsilon (previous first, previous second) < stop ∧
          definition73ActualCollisionOpenGapGate epsilon start
            (definition73ActualCollisionContactTime epsilon (previous first, previous second)) previous ∧
          definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
            (definition73ActualCollisionContactTime epsilon (previous first, previous second))
            stop (definition73ActualCollisionBranch r.epsilon_pos first second different previous)
        rw [selectedTime]
        refine ⟨⟨r.absoluteClockAtomTimes (schedule.atomAt index), strict, contact⟩,
          lower index le_rfl, upper index countBefore, gap, ?_⟩
        rw [← current]
        exact gate
      · change state endCount endBound =
          definition73ActualCollisionWordBranch r.epsilon_pos word
            (definition73ActualCollisionBranch r.epsilon_pos first second different previous)
        rw [← current]
        exact reader

/-- Every actual normalized E-reduction at an original closed-window query
has a bounded word satisfying the EXISTING genuine open-gap gate. All
preceding and terminal gap exclusions are consequences of the actual
E-certificate; the actual line labeling, clock and query reader are kept. -/
theorem associatedReduction_physicalQuery_boundedOpenGapCollisionWord
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau) :
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ data.incidence.atomCount ∧
      definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
        r.realClockOrigin ((query : ℝ) + r.realClockOrigin)
        (definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv r.realClockOrigin (certificate.trajectory 0)) ∧
      definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin) (certificate.trajectory query) =
        definition73ActualCollisionWordBranch r.epsilon_pos word
          (definition73PhysicalLineClockMeasurableEquiv
            r.lineParticleEquiv r.realClockOrigin (certificate.trajectory 0)) := by
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let presentations := r.moleculeWellFormed.definition73AtomBranchPresentationFamily
  let times : Definition73RealAtomTimes data.incidence :=
    fun atom => (r.events.eventTime atom : ℝ)
  have order : ∀ parent child, data.incidence.Parent parent child →
      times child < times parent := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
  obtain ⟨schedule, monotone, count, bounded, cut⟩ :=
    RawIncidence.exists_definition73ChronologicalStrictPastPrefix times order (query : ℝ)
  have stopIn : (query : ℝ) + r.realClockOrigin ≤
      (associatedTransportTime data tau : ℝ) + r.realClockOrigin :=
    add_le_add (NNReal.coe_le_coe.mpr queryIn.2) (le_refl r.realClockOrigin)
  have upper : ∀ index : Fin data.incidence.atomCount, index.val < count →
      r.absoluteClockAtomTimes (schedule.atomAt index) < (query : ℝ) + r.realClockOrigin := by
    intro index before
    have localBefore := (cut (schedule.atomAt index)).mp
      (by simpa only [schedule.indexOf_atomAt] using before)
    change times (schedule.atomAt index) + r.realClockOrigin <
      (query : ℝ) + r.realClockOrigin
    exact add_lt_add_of_lt_of_le localBefore (le_refl r.realClockOrigin)
  have terminalNext : ∀ index : Fin data.incidence.atomCount, index.val = count →
      (query : ℝ) + r.realClockOrigin ≤ r.absoluteClockAtomTimes (schedule.atomAt index) := by
    intro index atCount
    have localAfter : (query : ℝ) ≤ times (schedule.atomAt index) := by
      apply le_of_not_gt
      intro before
      have visited := (cut (schedule.atomAt index)).mpr before
      rw [schedule.indexOf_atomAt] at visited
      omega
    exact add_le_add localAfter (le_refl r.realClockOrigin)
  have initialPrevious : ∀ index : Fin data.incidence.atomCount, index.val + 1 = 0 →
      r.absoluteClockAtomTimes (schedule.atomAt index) ≤ r.realClockOrigin := by
    intro index impossible
    omega
  have lower : ∀ index : Fin data.incidence.atomCount, 0 ≤ index.val →
      r.realClockOrigin ≤ r.absoluteClockAtomTimes (schedule.atomAt index) := by
    intro index _
    exact le_add_of_nonneg_left (r.events.eventTime (schedule.atomAt index)).coe_nonneg
  obtain ⟨word, lengthBound, gate, output⟩ :=
    scheduledSuffix_boundedOpenGapCollisionWord certificate r schedule presentations monotone
      ((query : ℝ) + r.realClockOrigin) stopIn count bounded upper terminalNext count
      0 (Nat.zero_le _) (Nat.zero_add _) r.realClockOrigin (le_refl _) initialPrevious lower
  change definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
    r.realClockOrigin ((query : ℝ) + r.realClockOrigin)
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) at gate
  change (fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges hpath presentations count bounded line)) =
    definition73ActualCollisionWordBranch r.epsilon_pos word
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) at output
  rw [r.absoluteBottom_eq_physicalLineClock] at gate output
  have queryChart := r.absoluteClock_physicalQuery_eq_scheduledFrontier
    schedule presentations count bounded query queryIn cut
  exact ⟨word, Nat.le_trans lengthBound bounded, gate, queryChart.trans output⟩

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
