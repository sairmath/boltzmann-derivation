module

public import Boltzmann.HardSphere.ExtendedReductionNextEventMatching
public import Boltzmann.Molecule.ActualOpenGapTerminalWord
public import Boltzmann.HardSphere.ExtendedReductionFirstEventMatching

/-!
# Whole-word length and output rigidity for an actual E-reduction

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
Fix an actual normalized E-reduction and an original closed-window query.
For the literal prefix of events STRICTLY before that query, every word
admitted by the existing open-gap gate has exactly the prefix length and
the SAME full original-line output as the actual scheduled frontier.

Three pointwise boundary conditions remain explicit: no actual collision
at zero, no genuine lower contact in the own initial clock chart, and no
genuine lower contact on every actual successor. Separate existing AE
theorems supply these conditions; none is inferred here from finite counts
or open gaps. First-event matching starts the induction. Next-event
matching advances the SAME actual state, and the derived terminal gap
forces the remaining word to be empty, including a query equal to the
first unvisited event. Empty atom carriers and zero-length prefixes remain.

The result identifies length and full output, not an ordered pair list:
opposite pair orientations may encode the same update. No word-length
bound, desired state alignment, genericity beyond the displayed conditions,
converse E-realization, global selected-flow existence, measurability or
disjoint branch partition is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

private theorem actualSuccessor_openGapWord_length_and_output
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
    (cut : ∀ index : Fin data.incidence.atomCount, index.val < count ↔
      (r.events.eventTime (schedule.atomAt index) : ℝ) < (query : ℝ))
    (noSuccessor : ∀ index : Fin data.incidence.atomCount,
      let start := r.absoluteClockAtomTimes (schedule.atomAt index)
      let phases := fun line => r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          r.moleculeWellFormed.linePathWellFormed presentations
          (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
      ∀ first second : data.incidence.Line, first ≠ second →
        ¬ (start ∈ definition73IncomingTimes
            ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2) ∧
          ‖(phases first).1 - (phases second).1 +
            start • ((phases first).2 - (phases second).2)‖ = epsilon))
    (remaining : ℕ) :
    ∀ (index : Fin data.incidence.atomCount)
      (_finish : index.val + 1 + remaining = count)
      (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}),
      let phases := fun line => r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          r.moleculeWellFormed.linePathWellFormed presentations
          (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
      definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
        (r.absoluteClockAtomTimes (schedule.atomAt index))
        ((query : ℝ) + r.realClockOrigin) phases →
      word.length = remaining ∧
      definition73ActualCollisionWordBranch r.epsilon_pos word phases =
        (fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) := by
  classical
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let state (n : ℕ) (bounded : n ≤ data.incidence.atomCount) :
      Definition73LinePhaseConfiguration d data.incidence := fun line =>
    r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges hpath presentations n bounded line)
  have stopIn : (query : ℝ) + r.realClockOrigin ≤
      (associatedTransportTime data tau : ℝ) + r.realClockOrigin :=
    add_le_add (NNReal.coe_le_coe.mpr queryIn.2) (le_refl _)
  have terminalNext : ∀ other : Fin data.incidence.atomCount, other.val = count →
      (query : ℝ) + r.realClockOrigin ≤
        r.absoluteClockAtomTimes (schedule.atomAt other) := by
    intro other atCount
    have localAfter : (query : ℝ) ≤ (r.events.eventTime (schedule.atomAt other) : ℝ) := by
      apply le_of_not_gt
      intro before
      have visited := (cut other).mpr before
      omega
    exact add_le_add localAfter (le_refl _)
  induction remaining with
  | zero =>
      intro index finish word
      dsimp only
      intro admitted
      have countEq : count = index.val + 1 := by omega
      let phases := state (index.val + 1) (Nat.succ_le_of_lt index.isLt)
      have startIn : r.realClockOrigin ≤
          r.absoluteClockAtomTimes (schedule.atomAt index) :=
        le_add_of_nonneg_left (r.events.eventTime (schedule.atomAt index)).coe_nonneg
      have gap : definition73ActualCollisionOpenGapGate epsilon
          (r.absoluteClockAtomTimes (schedule.atomAt index))
          ((query : ℝ) + r.realClockOrigin) phases := by
        apply certificate.associatedReduction_actualCollisionOpenGapGate
          r schedule presentations monotone (index.val + 1) (Nat.succ_le_of_lt index.isLt)
          _ _ startIn stopIn
        · intro other atCount
          have same : other = index := Fin.ext (by omega)
          subst other
          exact le_refl _
        · intro other atCount
          exact terminalNext other (atCount.trans countEq.symm)
      have nil := definition73ActualCollisionWordOpenGapGate_eq_nil_of_no_contact
        r.epsilon_pos phases (r.absoluteClockAtomTimes (schedule.atomAt index))
        ((query : ℝ) + r.realClockOrigin) gap (noSuccessor index) word admitted
      subst word
      refine ⟨rfl, ?_⟩
      change state (index.val + 1) (Nat.succ_le_of_lt index.isLt) = state count hcount
      subst count
      rfl
  | succ remaining ih =>
      intro index finish word
      dsimp only
      intro admitted
      have nextBound : index.val + 1 < data.incidence.atomCount := by omega
      let nextIndex : Fin data.incidence.atomCount := ⟨index.val + 1, nextBound⟩
      let phases := state (index.val + 1) (Nat.succ_le_of_lt index.isLt)
      have nextBefore : r.events.eventTime (schedule.atomAt nextIndex) < query :=
        NNReal.coe_lt_coe.mp ((cut nextIndex).mp (by change index.val + 1 < count; omega))
      obtain ⟨head, tail, wordEq, selected, update⟩ :=
        certificate.associatedReduction_openGapWord_next_event_of_noLowerContact
          r schedule presentations monotone index nextBound query queryIn nextBefore word
          (noSuccessor index) admitted
      subst word
      have continuation : definition73ActualCollisionWordOpenGapGate r.epsilon_pos tail
          (definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2))
          ((query : ℝ) + r.realClockOrigin)
          (definition73ActualTwoLineCollisionMap epsilon head.1.1 head.1.2 phases) :=
        admitted.2.2.2.2
      rw [selected, update] at continuation
      have nextFinish : nextIndex.val + 1 + remaining = count := by
        change index.val + 1 + 1 + remaining = count
        omega
      obtain ⟨length, output⟩ := ih nextIndex nextFinish tail continuation
      constructor
      · simp only [List.length_cons, length]
      · rw [definition73ActualCollisionWordBranch_apply_cons]
        change definition73ActualCollisionWordBranch r.epsilon_pos tail
          (definition73ActualTwoLineCollisionMap epsilon head.1.1 head.1.2 phases) = _
        rw [update]
        exact output

/-- On the SAME own initial chart, every admitted word has the literal
strict-past event count and the actual full-frontier output. The three
displayed pointwise boundary exclusions remain explicit; no word coding
or independently selected trajectory is identified. -/
theorem associatedReduction_openGapWord_length_and_output_of_boundaryExclusion
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (noInitialCollision : ¬ CollisionAt epsilon certificate.trajectory 0)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
    (cut : ∀ atom, (schedule.indexOf atom).val < count ↔
      (r.events.eventTime atom : ℝ) < (query : ℝ))
    (noSuccessor : ∀ index : Fin data.incidence.atomCount,
      let start := r.absoluteClockAtomTimes (schedule.atomAt index)
      let phases := fun line => r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          r.moleculeWellFormed.linePathWellFormed presentations
          (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
      ∀ first second : data.incidence.Line, first ≠ second →
        ¬ (start ∈ definition73IncomingTimes
            ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2) ∧
          ‖(phases first).1 - (phases second).1 +
            start • ((phases first).2 - (phases second).2)‖ = epsilon))
    (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}) :
    let initial := definition73PhysicalLineClockMeasurableEquiv
      r.lineParticleEquiv r.realClockOrigin (certificate.trajectory 0)
    (∀ first second : data.incidence.Line, first ≠ second →
      ¬ (r.realClockOrigin ∈ definition73IncomingTimes
          ((initial first).1 - (initial second).1) ((initial first).2 - (initial second).2) ∧
        ‖(initial first).1 - (initial second).1 +
          r.realClockOrigin • ((initial first).2 - (initial second).2)‖ = epsilon)) →
    definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
      r.realClockOrigin ((query : ℝ) + r.realClockOrigin) initial →
    word.length = count ∧
      definition73ActualCollisionWordBranch r.epsilon_pos word initial =
        (fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) := by
  classical
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let initial := definition73PhysicalLineClockMeasurableEquiv
    r.lineParticleEquiv r.realClockOrigin (certificate.trajectory 0)
  change (∀ first second : data.incidence.Line, first ≠ second →
      ¬ (r.realClockOrigin ∈ definition73IncomingTimes
          ((initial first).1 - (initial second).1) ((initial first).2 - (initial second).2) ∧
        ‖(initial first).1 - (initial second).1 +
          r.realClockOrigin • ((initial first).2 - (initial second).2)‖ = epsilon)) →
    definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
      r.realClockOrigin ((query : ℝ) + r.realClockOrigin) initial →
    word.length = count ∧
      definition73ActualCollisionWordBranch r.epsilon_pos word initial =
        (fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges hpath presentations count hcount line))
  intro noInitialLower admitted
  have initialReader : initial = fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges hpath presentations 0 (Nat.zero_le _) line) := by
    change initial = fun line => r.absoluteClockEdgePhase
      (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
    exact r.absoluteBottom_eq_physicalLineClock.symm
  have indexCut : ∀ index : Fin data.incidence.atomCount, index.val < count ↔
      (r.events.eventTime (schedule.atomAt index) : ℝ) < (query : ℝ) := by
    intro index
    simpa only [schedule.indexOf_atomAt] using cut (schedule.atomAt index)
  by_cases empty : count = 0
  · subst count
    have stopIn : (query : ℝ) + r.realClockOrigin ≤
        (associatedTransportTime data tau : ℝ) + r.realClockOrigin :=
      add_le_add (NNReal.coe_le_coe.mpr queryIn.2) (le_refl _)
    have gap : definition73ActualCollisionOpenGapGate epsilon
        r.realClockOrigin ((query : ℝ) + r.realClockOrigin) initial := by
      rw [initialReader]
      apply certificate.associatedReduction_actualCollisionOpenGapGate
        r schedule presentations monotone 0 (Nat.zero_le _) _ _ (le_refl _) stopIn
      · intro other impossible
        omega
      · intro other _atZero
        have localAfter : (query : ℝ) ≤
            (r.events.eventTime (schedule.atomAt other) : ℝ) := by
          apply le_of_not_gt
          intro before
          have visited := (indexCut other).mpr before
          omega
        exact add_le_add localAfter (le_refl _)
    have nil := definition73ActualCollisionWordOpenGapGate_eq_nil_of_no_contact
      r.epsilon_pos initial r.realClockOrigin ((query : ℝ) + r.realClockOrigin)
      gap noInitialLower word admitted
    subst word
    exact ⟨rfl, initialReader⟩
  · have countPositive : 0 < count := Nat.pos_of_ne_zero empty
    have atomsPositive : 0 < data.incidence.atomCount := countPositive.trans_le hcount
    let firstIndex : Fin data.incidence.atomCount := ⟨0, atomsPositive⟩
    have firstBefore : r.events.eventTime (schedule.atomAt firstIndex) < query :=
      NNReal.coe_lt_coe.mp ((indexCut firstIndex).mp countPositive)
    obtain ⟨head, tail, wordEq, selected, update⟩ :=
      certificate.associatedReduction_openGapWord_first_event
        r schedule presentations monotone noInitialCollision atomsPositive
        query queryIn firstBefore word admitted
    subst word
    have continuation : definition73ActualCollisionWordOpenGapGate r.epsilon_pos tail
        (definition73ActualCollisionContactTime epsilon (initial head.1.1, initial head.1.2))
        ((query : ℝ) + r.realClockOrigin)
        (definition73ActualTwoLineCollisionMap epsilon head.1.1 head.1.2 initial) :=
      admitted.2.2.2.2
    rw [selected, update] at continuation
    have finish : firstIndex.val + 1 + (count - 1) = count := by
      change 0 + 1 + (count - 1) = count
      omega
    obtain ⟨length, output⟩ := actualSuccessor_openGapWord_length_and_output
      certificate r schedule presentations monotone query queryIn count hcount indexCut
      noSuccessor (count - 1) firstIndex finish tail continuation
    constructor
    · simp only [List.length_cons, length]
      omega
    · rw [definition73ActualCollisionWordBranch_apply_cons]
      change definition73ActualCollisionWordBranch r.epsilon_pos tail
        (definition73ActualTwoLineCollisionMap epsilon head.1.1 head.1.2 initial) = _
      rw [update]
      exact output

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
