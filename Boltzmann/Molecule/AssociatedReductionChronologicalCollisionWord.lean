module

public import Boltzmann.Molecule.ActualCollisionWordChronologicalGate
public import Boltzmann.Molecule.AssociatedReductionPhysicalQueryCollisionWord

/-!
# Actual reductions supply bounded chronological collision words

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Remark 3.24(1)
and Appendix A, printed pages 27--28, 33 and 186--188. The original
admissible trajectory is left continuous at a collision. Its query reader
therefore visits precisely the atoms STRICTLY before that query.

The actual weak chronological atom schedule is constructed from the
certificate's parent-time order. A suffix induction prepends each genuine
C-collision, using its actual selected contact time on the current full
line tuple. O-atoms leave that tuple unchanged and are skipped. Consequently
the existing chronological gate holds on the constructed word, including
simultaneous unrelated events and all complementary coordinates. No list
of independent times or desired-order premise is supplied to the final
theorem. The word length is bounded by the ORIGINAL atom count.

The physical charts keep the actual line labeling and absolute origin.
This is one-way coverage by genuine chronological branches, not a converse
governing-rule characterization, disjoint partition, selected-flow
measurability statement, or full transport integral law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

private theorem scheduledSuffix_boundedChronologicalCollisionWord
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d N}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone (fun index => r.absoluteClockAtomTimes (schedule.atomAt index)))
    (stop : ℝ) (endCount : ℕ) (endBound : endCount ≤ data.incidence.atomCount)
    (upper : ∀ index : Fin data.incidence.atomCount, index.val < endCount →
      r.absoluteClockAtomTimes (schedule.atomAt index) < stop)
    (remaining : ℕ) :
    ∀ (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
      (_finish : count + remaining = endCount) (start : ℝ)
      (_lower : ∀ index : Fin data.incidence.atomCount, count ≤ index.val →
        start ≤ r.absoluteClockAtomTimes (schedule.atomAt index)),
      ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
        word.length ≤ remaining ∧
        definition73ActualCollisionWordChronologicalGate r.epsilon_pos word start stop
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
  induction remaining with
  | zero =>
      intro count hcount finish start lower
      have countEq : count = endCount := by omega
      subst count
      exact ⟨[], Nat.le_refl 0, trivial, rfl⟩
  | succ remaining ih =>
      intro count hcount finish start lower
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
      cases kind : data.incidence.atomKind (schedule.atomAt index) with
      | C =>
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
          have tailLower : ∀ later : Fin data.incidence.atomCount, count + 1 ≤ later.val →
              r.absoluteClockAtomTimes (schedule.atomAt index) ≤
                r.absoluteClockAtomTimes (schedule.atomAt later) := by
            intro later laterBound
            apply monotone
            change count ≤ later.val
            omega
          obtain ⟨word, lengthBound, gate, reader⟩ :=
            ih (count + 1) nextBound nextFinish
              (r.absoluteClockAtomTimes (schedule.atomAt index)) tailLower
          change definition73ActualCollisionWordChronologicalGate r.epsilon_pos word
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
              definition73ActualCollisionWordChronologicalGate r.epsilon_pos word
                (definition73ActualCollisionContactTime epsilon (previous first, previous second))
                stop (definition73ActualCollisionBranch r.epsilon_pos first second different previous)
            rw [selectedTime]
            refine ⟨⟨r.absoluteClockAtomTimes (schedule.atomAt index), strict, contact⟩,
              lower index le_rfl, upper index countBefore, ?_⟩
            rw [← current]
            exact gate
          · change state endCount endBound =
              definition73ActualCollisionWordBranch r.epsilon_pos word
                (definition73ActualCollisionBranch r.epsilon_pos first second different previous)
            rw [← current]
            exact reader
      | O =>
          have unchanged : presentation.outgoingPhasePair r.absoluteClockEdgePhase =
              presentation.incomingPhasePair r.absoluteClockEdgePhase := by
            simpa only [kind, definition73SerialOutput,
              RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
              RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair] using
              r.absoluteClockEdgePhase_topPair_eq_serialOutput presentation
          have same : next = previous := by
            rw [update, unchanged, ← incoming, Function.update_eq_self,
              Function.update_eq_self]
          have tailLower : ∀ later : Fin data.incidence.atomCount, count + 1 ≤ later.val →
              start ≤ r.absoluteClockAtomTimes (schedule.atomAt later) := by
            intro later laterBound
            exact lower later (Nat.le_trans (Nat.le_succ count) laterBound)
          obtain ⟨word, lengthBound, gate, reader⟩ :=
            ih (count + 1) nextBound nextFinish start tailLower
          change definition73ActualCollisionWordChronologicalGate
            r.epsilon_pos word start stop next at gate
          change state endCount endBound =
            definition73ActualCollisionWordBranch r.epsilon_pos word next at reader
          rw [same] at gate reader
          exact ⟨word, Nat.le_trans lengthBound (Nat.le_succ remaining), gate, reader⟩

/-- Every actual normalized reduction at an original closed-window query
has a bounded word in the EXISTING genuine chronological gate. Its contact
times are the actual selectors on successive full states, the lower bound
is the original absolute origin, and atoms at the query are excluded. -/
theorem absoluteClock_physicalQuery_boundedChronologicalCollisionWord
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau) :
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ data.incidence.atomCount ∧
      definition73ActualCollisionWordChronologicalGate r.epsilon_pos word
        r.realClockOrigin ((query : ℝ) + r.realClockOrigin)
        (definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv r.realClockOrigin (gamma 0)) ∧
      definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin) (gamma query) =
        definition73ActualCollisionWordBranch r.epsilon_pos word
          (definition73PhysicalLineClockMeasurableEquiv
            r.lineParticleEquiv r.realClockOrigin (gamma 0)) := by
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
  have absoluteMonotone :
      Monotone (fun index => r.absoluteClockAtomTimes (schedule.atomAt index)) := by
    intro first second before
    change times (schedule.atomAt first) + r.realClockOrigin ≤
      times (schedule.atomAt second) + r.realClockOrigin
    exact add_le_add (monotone before) (le_refl r.realClockOrigin)
  have upper : ∀ index : Fin data.incidence.atomCount, index.val < count →
      r.absoluteClockAtomTimes (schedule.atomAt index) < (query : ℝ) + r.realClockOrigin := by
    intro index before
    have localBefore := (cut (schedule.atomAt index)).mp
      (by simpa only [schedule.indexOf_atomAt] using before)
    change times (schedule.atomAt index) + r.realClockOrigin <
      (query : ℝ) + r.realClockOrigin
    exact add_lt_add_of_lt_of_le localBefore (le_refl r.realClockOrigin)
  have lower : ∀ index : Fin data.incidence.atomCount, 0 ≤ index.val →
      r.realClockOrigin ≤ r.absoluteClockAtomTimes (schedule.atomAt index) := by
    intro index _
    exact le_add_of_nonneg_left (r.events.eventTime (schedule.atomAt index)).coe_nonneg
  obtain ⟨word, lengthBound, gate, output⟩ :=
    scheduledSuffix_boundedChronologicalCollisionWord r schedule presentations absoluteMonotone
      ((query : ℝ) + r.realClockOrigin) count bounded upper count
      0 (Nat.zero_le _) (Nat.zero_add _) r.realClockOrigin lower
  change definition73ActualCollisionWordChronologicalGate r.epsilon_pos word
    r.realClockOrigin ((query : ℝ) + r.realClockOrigin)
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) at gate
  change (fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges hpath presentations count bounded line)) =
    definition73ActualCollisionWordBranch r.epsilon_pos word
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) at output
  rw [r.absoluteBottom_eq_physicalLineClock] at gate output
  have queryReader (line : data.incidence.Line) :
      gamma query (r.lineParticleEquiv line) =
        Kinetic.freeTransport ((query : ℝ) + r.realClockOrigin)
          (r.absoluteClockEdgePhase
            (schedule.definition73ScheduledFrontierEdges
              hpath presentations count bounded line)) := by
    let edge := schedule.definition73ScheduledFrontierEdges
      hpath presentations count bounded line
    have cell := schedule.definition73ScheduledFrontierEdges_mem_edgeTimeCell
      hpath presentations times query count bounded cut line
    have recovered := congrFun
      (r.eqOn_definition73AssembledTrajectory_localClock queryIn)
      (r.lineParticleEquiv line)
    have assembled := hpath.definition73AssembledTrajectory_of_mem_edgeTimeCell
      r.lineParticleEquiv r.localClockEdgePhase times order edge query cell
    have owner : data.incidence.lineOfEdge edge = line :=
      schedule.lineOfEdge_definition73ScheduledFrontierEdges
        hpath presentations count bounded line
    rw [owner] at assembled
    exact recovered.trans
      (assembled.trans (r.freeTransport_absoluteClockEdgePhase edge (query : ℝ)).symm)
  have queryChart :
      definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin) (gamma query) =
        (fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            hpath presentations count bounded line)) := by
    funext line
    rw [definition73PhysicalLineClockMeasurableEquiv_apply,
      queryReader, ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]
  exact ⟨word, Nat.le_trans lengthBound bounded, gate, queryChart.trans output⟩

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
