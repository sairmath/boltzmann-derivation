module

public import Boltzmann.HardSphere.ExtendedReductionOpenGapGate
public import Boltzmann.HardSphere.ExtendedReductionEventUpdateRigidity
public import Boltzmann.Molecule.ActualCollisionWordOpenGapGate

/-!
# First-event matching for an actual E-reduction and an open-gap word

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
Fix the SAME normalized E-certificate, its actual reduction and a weakly
chronological original-atom schedule. If there is no collision at time zero
and the first actual event precedes the original closed-window query, ANY
word admitted by the existing open-gap gate on the actual physical initial
chart has a first pair. Its selected contact time equals that first actual
event, and its full-line update is exactly the actual successor frontier.

Neither the candidate's positive initial contact time nor its time, pair or
outgoing-state agreement is assumed. A candidate contact at the lower
endpoint gives a physical pre-collision at zero and contradicts the explicit
initial exclusion. The two genuine open gaps then compare the two strictly
positive first contacts. The already proved event-update rigidity identifies
the resulting full tuple without choosing an orientation for the head pair.

The exclusion of an actual collision at zero is an explicit hypothesis; it
can later be obtained almost everywhere from the source-exact fixed-time
Alexander input. No such hypothesis is silently derived pointwise. No
recursive uniqueness beyond the first event, outgoing-endpoint regularity,
grazing exclusion, converse E-realization, selected-flow measurability or
disjoint partition of ordered collision words is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- On the OWN physical initial chart, an arbitrary admitted word has a
head at the actual first event and produces the SAME successor frontier.
Only the genuine absence of a collision at zero is added to the actual
E-certificate; all contact, gap and phase-alignment facts are derived. -/
theorem associatedReduction_openGapWord_first_event
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (noInitialCollision : ¬ CollisionAt epsilon certificate.trajectory 0)
    (positive : 0 < data.incidence.atomCount)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (firstBefore : r.events.eventTime (schedule.atomAt ⟨0, positive⟩) < query)
    (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}) :
    let initial := definition73PhysicalLineClockMeasurableEquiv
      r.lineParticleEquiv r.realClockOrigin (certificate.trajectory 0)
    definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
      r.realClockOrigin ((query : ℝ) + r.realClockOrigin) initial →
    ∃ (head : {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2})
      (tail : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}),
      word = head :: tail ∧
      definition73ActualCollisionContactTime epsilon (initial head.1.1, initial head.1.2) =
        r.absoluteClockAtomTimes (schedule.atomAt ⟨0, positive⟩) ∧
      definition73ActualTwoLineCollisionMap epsilon head.1.1 head.1.2 initial =
        (fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            r.moleculeWellFormed.linePathWellFormed presentations 1 positive line)) := by
  classical
  let index : Fin data.incidence.atomCount := ⟨0, positive⟩
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let initial : Definition73LinePhaseConfiguration d data.incidence :=
    fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges hpath presentations 0 (Nat.zero_le _) line)
  have initialReader : initial = definition73PhysicalLineClockMeasurableEquiv
      r.lineParticleEquiv r.realClockOrigin (certificate.trajectory 0) := by
    change (fun line => r.absoluteClockEdgePhase
      (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) = _
    exact r.absoluteBottom_eq_physicalLineClock
  dsimp only
  rw [← initialReader]
  intro admitted
  have hC : data.incidence.atomKind atom = .C :=
    certificate.associatedReduction_isCMolecule r atom
  have actualCollision : CollisionAt epsilon certificate.trajectory
      (r.events.eventTime atom) := by
    rw [r.events.collision_time ⟨atom, hC⟩]
    exact (r.events.collisionEquiv ⟨atom, hC⟩).collisionAt
  have localPositive : 0 < (r.events.eventTime atom : ℝ) := by
    by_contra notPositive
    have zeroReal : (r.events.eventTime atom : ℝ) = 0 :=
      le_antisymm (le_of_not_gt notPositive) (r.events.eventTime atom).coe_nonneg
    have zeroTime : r.events.eventTime atom = 0 := NNReal.coe_injective zeroReal
    exact noInitialCollision (zeroTime ▸ actualCollision)
  have actualAfterStart : r.realClockOrigin < r.absoluteClockAtomTimes atom := by
    change r.realClockOrigin < (r.events.eventTime atom : ℝ) + r.realClockOrigin
    linarith
  have actualBeforeStop : r.absoluteClockAtomTimes atom <
      (query : ℝ) + r.realClockOrigin := by
    have firstReal : (r.events.eventTime atom : ℝ) < (query : ℝ) :=
      NNReal.coe_lt_coe.mpr firstBefore
    change (r.events.eventTime atom : ℝ) + r.realClockOrigin < _
    linarith
  have actualIn : r.absoluteClockAtomTimes atom ≤
      (associatedTransportTime data tau : ℝ) + r.realClockOrigin :=
    actualBeforeStop.le.trans
      (by linarith [NNReal.coe_le_coe.mpr queryIn.2])
  have actualGap : definition73ActualCollisionOpenGapGate epsilon
      r.realClockOrigin (r.absoluteClockAtomTimes atom) initial := by
    apply certificate.associatedReduction_actualCollisionOpenGapGate
      r schedule presentations monotone 0 (Nat.zero_le _)
      r.realClockOrigin (r.absoluteClockAtomTimes atom) (le_refl _) actualIn
    · intro other impossible
      omega
    · intro other atZero
      have same : other = index := Fin.ext atZero
      subst other
      exact le_refl _
  let left := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
  let right := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
  have different : left ≠ right := by
    let pair : data.incidence.BottomPortPair atom :=
      ⟨presentation.bottomFirst, presentation.bottomSecond,
        presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
    exact pair.lineOfPortEdge_ne hpath
  have incoming : (initial left, initial right) =
      presentation.incomingPhasePair r.absoluteClockEdgePhase := by
    apply Prod.ext
    · exact congrArg r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
          presentation.bottomFirst presentation.bottomFirst_mem)
    · exact congrArg r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
          presentation.bottomSecond presentation.bottomSecond_mem)
  have actualStrict := r.absoluteClock_incomingTime_of_C presentation hC
  have actualRadius := (r.absoluteClock_separationNorm_and_incomingCoefficient presentation).1
  rw [← incoming] at actualStrict actualRadius
  have actualMember : (initial left, initial right) ∈
      definition73StrictIncomingContactDomain epsilon :=
    ⟨r.absoluteClockAtomTimes atom, actualStrict, actualRadius⟩
  have actualSelected : definition73ActualCollisionContactTime epsilon
      (initial left, initial right) = r.absoluteClockAtomTimes atom :=
    definition73ActualCollisionContactTime_eq_of_contact epsilon
      (initial left, initial right) actualStrict actualRadius
  cases word with
  | nil =>
      change definition73ActualCollisionOpenGapGate epsilon r.realClockOrigin
        ((query : ℝ) + r.realClockOrigin) initial at admitted
      have impossible := admitted left right different actualMember
      apply False.elim
      apply impossible
      rw [actualSelected]
      exact ⟨actualAfterStart, actualBeforeStop⟩
  | cons head tail =>
      change initial ∈
          (definition73ActualCollisionBranch r.epsilon_pos head.1.1 head.1.2 head.2).source ∧
        r.realClockOrigin ≤ definition73ActualCollisionContactTime epsilon
          (initial head.1.1, initial head.1.2) ∧
        definition73ActualCollisionContactTime epsilon
          (initial head.1.1, initial head.1.2) < (query : ℝ) + r.realClockOrigin ∧
        definition73ActualCollisionOpenGapGate epsilon r.realClockOrigin
          (definition73ActualCollisionContactTime epsilon (initial head.1.1, initial head.1.2))
          initial ∧
        definition73ActualCollisionWordOpenGapGate r.epsilon_pos tail
          (definition73ActualCollisionContactTime epsilon (initial head.1.1, initial head.1.2))
          ((query : ℝ) + r.realClockOrigin)
          (definition73ActualCollisionBranch r.epsilon_pos head.1.1 head.1.2 head.2 initial)
        at admitted
      let selected := definition73ActualCollisionContactTime epsilon
        (initial head.1.1, initial head.1.2)
      have member : (initial head.1.1, initial head.1.2) ∈
          definition73StrictIncomingContactDomain epsilon := admitted.1
      have headAfterStart : r.realClockOrigin < selected := by
        by_contra notAfter
        have atStart : selected = r.realClockOrigin :=
          le_antisymm (le_of_not_gt notAfter) admitted.2.1
        have contact := definition73ActualCollisionContactTime_spec epsilon
          (z := (initial head.1.1, initial head.1.2)) member
        change selected ∈ definition73IncomingTimes
            ((initial head.1.1).1 - (initial head.1.2).1)
            ((initial head.1.1).2 - (initial head.1.2).2) ∧
          ‖(initial head.1.1).1 - (initial head.1.2).1 +
            selected • ((initial head.1.1).2 - (initial head.1.2).2)‖ = epsilon at contact
        rw [atStart] at contact
        have zeroWindow : (0 : ℝ≥0) ∈ associatedReductionTimeWindow data tau :=
          ⟨le_refl _, zero_le⟩
        have zeroCut : ∀ other, (schedule.indexOf other).val < 0 ↔
            (r.events.eventTime other : ℝ) < ((0 : ℝ≥0) : ℝ) := by
          intro other
          constructor
          · intro impossible
            omega
          · intro negative
            exact ((not_lt_of_ge (r.events.eventTime other).coe_nonneg) negative).elim
        have physical := r.precollisionalAt_scheduledFrontier_of_strictContact
          schedule presentations 0 (Nat.zero_le _) 0 zeroWindow zeroCut
          head.1.1 head.1.2 head.2
          (by simpa only [NNReal.coe_zero, zero_add] using contact.1)
          (by simpa only [NNReal.coe_zero, zero_add] using contact.2)
        exact noInitialCollision
          ((certificate.collisionAt_iff_exists_precollisional 0).mpr
            ⟨r.lineParticleEquiv head.1.1, r.lineParticleEquiv head.1.2,
              _, physical⟩)
      have selectedEq : selected = r.absoluteClockAtomTimes atom := by
        apply le_antisymm
        · apply le_of_not_gt
          intro actualBefore
          have impossible := admitted.2.2.2.1 left right different actualMember
          apply impossible
          rw [actualSelected]
          exact ⟨actualAfterStart, actualBefore⟩
        · apply le_of_not_gt
          intro candidateBefore
          exact actualGap head.1.1 head.1.2 head.2 member
            ⟨headAfterStart, candidateBefore⟩
      refine ⟨head, tail, rfl, selectedEq, ?_⟩
      exact certificate.associatedReduction_actualCollisionMap_eq_scheduledPostFrontier
        r schedule presentations monotone index head.1.1 head.1.2 head.2 member selectedEq

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
