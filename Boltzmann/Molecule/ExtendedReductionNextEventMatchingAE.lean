module

public import Boltzmann.HardSphere.ExtendedReductionNextEventMatching
public import Boltzmann.Molecule.ExtendedReductionUniformSuccessorContactExclusion

/-!
# Almost-everywhere matching of the next actual E-event

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
The ONE physical initial AE set already proved for all actual successor
endpoints supplies the exact no-lower-contact premise of next-event
matching. Thus every admitted word on any actual successor begins at the
next represented event and has the same full original-line update,
whenever that next event precedes the original closed-window query.

AE precedes all actual certificates, reductions, schedules, presentations,
successors, real queries and candidate words. No time-indexed null union
is used, and no contact exclusion or phase matching is added as a premise.
This is still a one-step result, not the induction identifying the whole
candidate word, its chronological coding, or a converse E-realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- On ONE physical initial full-volume set, next-event time and full
update matching hold after every actual E-event, with no extra lower
endpoint genericity hypothesis. Original clocks and carriers are kept. -/
theorem ae_extendedReduction_openGapWord_next_event
    (data : MoleculeData) {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (tau : ℝ≥0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (certificate : HardSphere.ExtendedDynamicsCertificate epsilon initial)
        (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
        (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (_monotone : Monotone
          (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
        (index : Fin data.incidence.atomCount)
        (nextBound : index.val + 1 < data.incidence.atomCount)
        (query : ℝ≥0) (_queryIn : query ∈ associatedReductionTimeWindow data tau)
        (_nextBefore : r.events.eventTime
          (schedule.atomAt ⟨index.val + 1, nextBound⟩) < query)
        (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}),
        let nextIndex : Fin data.incidence.atomCount := ⟨index.val + 1, nextBound⟩
        let phases := fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            r.moleculeWellFormed.linePathWellFormed presentations
            (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
        definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
          (r.absoluteClockAtomTimes (schedule.atomAt index))
          ((query : ℝ) + r.realClockOrigin) phases →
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
  filter_upwards [ae_extendedReduction_allSuccessors_noImmediateStrictContact
    data hd he tau] with initial noLower
  intro certificate r schedule presentations monotone index nextBound
    query queryIn nextBefore word
  exact certificate.associatedReduction_openGapWord_next_event_of_noLowerContact
    r schedule presentations monotone index nextBound query queryIn nextBefore word
      (noLower certificate r schedule presentations monotone index)

end

end Boltzmann.Molecule
