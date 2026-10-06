module

public import Boltzmann.HardSphere.UniformInitialCollisionExclusion
public import Boltzmann.HardSphere.ExtendedReductionFirstEventMatching

/-!
# Almost-everywhere first-event matching without an initial genericity premise

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
The exact initial contact-boundary theorem supplies one initial full-volume
set before ALL actual E-certificates, reductions and candidate words.
It discharges the explicit no-collision-at-zero premise of the existing
first-event matching theorem. The actual initial condition then identifies
the SAME physical initial chart with the user-facing initial configuration.

This is only the first event, when an actual first event strictly precedes
the query. Both the word and original bounded query remain explicit.
Ordered head pairs are not identified: reversed orientations may encode
the same physical update. No recursive matching, converse realization,
disjoint partition or chosen-flow existence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- A single physical initial full-volume set gives first-event time and
full-update matching for every actual E-reduction and every admitted word.
The no-collision-at-zero fact is DERIVED, not an added hypothesis. -/
theorem ae_extendedReduction_openGapWord_first_event
    (data : MoleculeData) {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (tau : ℝ≥0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (certificate : HardSphere.ExtendedDynamicsCertificate epsilon initial)
        (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
        (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (_monotone : Monotone
          (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
        (positive : 0 < data.incidence.atomCount)
        (query : ℝ≥0) (_queryIn : query ∈ associatedReductionTimeWindow data tau)
        (_firstBefore : r.events.eventTime (schedule.atomAt ⟨0, positive⟩) < query)
        (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}),
        let phases := definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv r.realClockOrigin initial
        definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
          r.realClockOrigin ((query : ℝ) + r.realClockOrigin) phases →
        ∃ (head : {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2})
          (tail : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}),
          word = head :: tail ∧
          definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2) =
            r.absoluteClockAtomTimes (schedule.atomAt ⟨0, positive⟩) ∧
          definition73ActualTwoLineCollisionMap epsilon head.1.1 head.1.2 phases =
            (fun line => r.absoluteClockEdgePhase
              (schedule.definition73ScheduledFrontierEdges
                r.moleculeWellFormed.linePathWellFormed presentations 1 positive line)) := by
  filter_upwards [HardSphere.ae_allTrajectories_noInitialCollision
    (d := d) (N := data.incidence.lineCount) he] with initial noInitial
  intro certificate r schedule presentations monotone positive query queryIn firstBefore word
  have matched := certificate.associatedReduction_openGapWord_first_event
    r schedule presentations monotone
      (noInitial certificate.trajectory certificate.initial)
      positive query queryIn firstBefore word
  simpa only [certificate.initial] using matched

end

end Boltzmann.Molecule
