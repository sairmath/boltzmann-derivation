module

public import Boltzmann.HardSphere.ExtendedReductionSuccessorContactExclusion
public import Boltzmann.Molecule.ExtendedReductionUniformEventThirdContactExclusion

/-!
# Uniform actual successor-endpoint exclusion, with genericity derived

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
The already proved ONE physical initial full-volume set excludes third
contacts at all represented E-events. Applying the pointwise successor
geometry inside that same set excludes any strict incoming radius contact
on ANY distinct original pair at the successor's own event clock.

The AE quantifier precedes every actual certificate, reduction, schedule,
presentation, event index and candidate pair. The only order premise is
weak chronology of the supplied schedule; time injectivity and every
physical/frontier alignment are derived by the existing E theorems.
No extra third-contact or outgoing-regularity hypothesis remains.

This concerns actual finite reductions of fixed data and width, including
their terminal-event outgoing limits. It does not identify incoming and
outgoing full phases, cover arbitrary unrepresented histories, assert a
measurable selected flow, or prove global separation or recursive matching.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- ONE ordinary physical initial AE set excludes lower-endpoint strict
contacts on every actual E-successor and every original pair. The physical
third-contact premise of the pointwise lemma is entirely discharged. -/
theorem ae_extendedReduction_allSuccessors_noImmediateStrictContact
    (data : MoleculeData) {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (tau : ℝ≥0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (certificate : HardSphere.ExtendedDynamicsCertificate epsilon initial)
        (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
        (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (_monotone : Monotone
          (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
        (index : Fin data.incidence.atomCount),
        let clock := r.absoluteClockAtomTimes (schedule.atomAt index)
        let next := fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            r.moleculeWellFormed.linePathWellFormed presentations
            (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
        ∀ (first second : data.incidence.Line), first ≠ second →
          ¬ (clock ∈ definition73IncomingTimes
              ((next first).1 - (next second).1) ((next first).2 - (next second).2) ∧
            ‖(next first).1 - (next second).1 +
              clock • ((next first).2 - (next second).2)‖ = epsilon) := by
  filter_upwards [ae_extendedReduction_allEvents_noThirdContact data hd he tau]
    with initial noThird
  intro certificate r schedule presentations monotone index
  exact certificate.associatedReduction_scheduledPostFrontier_no_strictContact_at_event
    r schedule presentations monotone index
      (noThird certificate r presentations (schedule.atomAt index))

end

end Boltzmann.Molecule
