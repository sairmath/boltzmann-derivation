module

public import Boltzmann.HardSphere.ExtendedReductionFrontierRightGerm

/-!
# Actual successor-frontier positions equal the incoming event positions

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
The actual successor tuple is already proved to be the outgoing right
limit in the reduction's OWN physical labels. Every actual position is
continuous at the event. Uniqueness of these position limits therefore
identifies EVERY successor position with the incoming event position.

Only positions are equated: the two active velocities jump, and the
incoming event value is not replaced by the whole outgoing phase.
The argument includes zero and terminal-window events because the
certificate is global and the right filter on nonnegative time is
nontrivial. No later in-window query or separation premise is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule Filter Topology Set
open scoped NNReal

noncomputable section

/-- Every original line has the SAME physical event position in the
outgoing frontier and the actual incoming event, by position continuity.
This deliberately asserts no equality of the two active velocities. -/
theorem associatedReduction_scheduledPostFrontier_position_eq_event
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (index : Fin data.incidence.atomCount) (line : data.incidence.Line) :
    (Kinetic.freeTransport (r.absoluteClockAtomTimes (schedule.atomAt index))
      (r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          r.moleculeWellFormed.linePathWellFormed presentations
          (index.val + 1) (Nat.succ_le_of_lt index.isLt) line))).1 =
      (certificate.trajectory (r.events.eventTime (schedule.atomAt index))
        (r.lineParticleEquiv line)).1 := by
  have outgoing := (tendsto_pi_nhds.mp
    (certificate.associatedReduction_scheduledPostFrontier_rightGerm
      r schedule presentations monotone index) line).fst_nhds
  have incoming : Tendsto
      (fun query => (certificate.trajectory query (r.lineParticleEquiv line)).1)
      (𝓝[Ioi (r.events.eventTime (schedule.atomAt index))]
        (r.events.eventTime (schedule.atomAt index)))
      (𝓝 (certificate.trajectory (r.events.eventTime (schedule.atomAt index))
        (r.lineParticleEquiv line)).1) :=
    (certificate.admissible.positionContinuous
      (r.lineParticleEquiv line)).continuousAt.continuousWithinAt.tendsto
  exact tendsto_nhds_unique outgoing incoming

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
