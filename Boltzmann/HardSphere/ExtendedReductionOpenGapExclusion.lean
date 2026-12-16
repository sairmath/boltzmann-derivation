module

public import Boltzmann.HardSphere.ExtendedReductionFrontierContactExclusion

/-!
# Actual E-frontiers exclude strict contact inside their event gaps

Locked source: arXiv:2408.07818v3, Definitions 3.5, 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
The ORIGINAL event clock of a genuine weak chronological schedule has no
listed atom at a query strictly between its two neighboring event times.
The neighbor conditions are quantified on the original finite index
carrier, so zero, full and empty prefixes need no fabricated endpoint.

For the SAME actual E-trajectory, this derived event gap and the proved
strict-past frontier reader exclude strict incoming affine radius contact
between ANY two distinct original frontier lines at the query. Neither
an unlisted-time premise nor a no-contact or phase-alignment premise is
added. Both event-gap inequalities remain STRICT. In particular, no
outgoing lower-endpoint reader, selected-flow construction, complete
chronological-word characterization or measurable partition is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open scoped NNReal

/-- In a genuine weak chronological schedule, strict inequalities at the
two literal neighboring atoms exclude EVERY original event at the query.
This statement uses no E-dynamics or normalized-particle-carrier premise. -/
theorem eventTime_ne_query_of_chronological_openGap
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d N}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount) (query : ℝ≥0)
    (lower : ∀ index : Fin data.incidence.atomCount, index.val + 1 = count →
      (r.events.eventTime (schedule.atomAt index) : ℝ) < (query : ℝ))
    (upper : ∀ index : Fin data.incidence.atomCount, index.val = count →
      (query : ℝ) < (r.events.eventTime (schedule.atomAt index) : ℝ)) :
    ∀ atom : data.incidence.Atom, r.events.eventTime atom ≠ query := by
  intro atom equal
  have realEqual : (r.events.eventTime atom : ℝ) = (query : ℝ) :=
    congrArg (fun time : ℝ≥0 => (time : ℝ)) equal
  by_cases visited : (schedule.indexOf atom).val < count
  · let previous : Fin data.incidence.atomCount := ⟨count - 1, by omega⟩
    have previousIndex : previous.val + 1 = count := by
      dsimp only [previous]
      omega
    have indexBefore : schedule.indexOf atom ≤ previous := by
      change (schedule.indexOf atom).val ≤ count - 1
      omega
    have timeBefore : (r.events.eventTime atom : ℝ) ≤
        (r.events.eventTime (schedule.atomAt previous) : ℝ) := by
      simpa only [schedule.atomAt_indexOf] using monotone indexBefore
    exact (ne_of_lt (timeBefore.trans_lt (lower previous previousIndex))) realEqual
  · have indexAfter : count ≤ (schedule.indexOf atom).val := Nat.le_of_not_gt visited
    let next : Fin data.incidence.atomCount :=
      ⟨count, Nat.lt_of_le_of_lt indexAfter (schedule.indexOf atom).isLt⟩
    have timeAfter : (r.events.eventTime (schedule.atomAt next) : ℝ) ≤
        (r.events.eventTime atom : ℝ) := by
      simpa only [schedule.atomAt_indexOf] using
        monotone (show next ≤ schedule.indexOf atom from indexAfter)
    exact (ne_of_lt ((upper next rfl).trans_le timeAfter)) realEqual.symm

end Boltzmann.Molecule.AssociatedTopologicalReduction

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- No distinct pair of ORIGINAL frontier lines can have strict incoming
affine radius contact at an actual open-gap query of the SAME certified
E-trajectory. The strict-past cut and absence of an event at that time are
both derived from chronology and the literal two neighboring bounds. -/
theorem associatedReduction_no_strictContact_at_openGap_frontier
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (lower : ∀ index : Fin data.incidence.atomCount, index.val + 1 = count →
      (r.events.eventTime (schedule.atomAt index) : ℝ) < (query : ℝ))
    (upper : ∀ index : Fin data.incidence.atomCount, index.val = count →
      (query : ℝ) < (r.events.eventTime (schedule.atomAt index) : ℝ))
    (first second : data.incidence.Line) (different : first ≠ second) :
    let phases := fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges
        r.moleculeWellFormed.linePathWellFormed presentations count hcount line)
    let incoming := (phases first, phases second)
    let clock := (query : ℝ) + r.realClockOrigin
    ¬ (clock ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
      ‖incoming.1.1 - incoming.2.1 + clock • (incoming.1.2 - incoming.2.2)‖ = epsilon) :=
  certificate.associatedReduction_no_strictContact_at_unlisted_frontier
    r schedule presentations count hcount query queryIn
    (r.strictPastCut_of_chronological_neighbors schedule monotone count hcount query lower
      (fun index atCount => (upper index atCount).le))
    (r.eventTime_ne_query_of_chronological_openGap schedule monotone count hcount query lower upper)
    first second different

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
