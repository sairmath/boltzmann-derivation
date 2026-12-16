module

public import Boltzmann.HardSphere.ExtendedReductionOpenGapExclusion
public import Boltzmann.Molecule.ActualCollisionOpenGapGate

/-!
# Actual E-frontiers satisfy the literal open-gap contact gate

Locked source: arXiv:2408.07818v3, Definitions 3.5, 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
An actual weak chronological frontier satisfies the existing real-clock
open-gap gate on any gap inside its ORIGINAL clocked closed window whose
previous/next neighboring event bounds hold. Only those NONSTRICT endpoint
and neighbor bounds are supplied. No unlisted-time, absent-contact, phase
alignment, or gate-validity premise is supplied.

For an actual contact time strictly inside the real gap, subtracting the
SAME reduction clock origin constructs a genuine nonnegative query in the
original closed trajectory window. The neighbor inequalities become strict
at that query; the proved E event completeness and frontier reader exclude
its genuine incoming radius contact. The exact measurable contact selector
is used only on its actual existence domain, where its contact law is proved.

The carrier is the complete ORIGINAL line type. The previous/next neighbor
conditions are vacuous for absent neighbors, including empty schedules and
zero/full prefixes. No order between start and stop is needed: an empty or
reversed open gap is harmless. This is a necessary actual-frontier constraint,
not a converse realization theorem, source-flow existence, E/O comparison,
selected-flow uniqueness, or measurable/disjoint chronological partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The actual original-line frontier of the SAME certified E-reduction
satisfies the literal selector-based open-gap gate. Original closed-window
and non-strict neighboring-event bounds alone imply the gate; the contact
time, strict local query bounds and absence of contact are derived. -/
theorem associatedReduction_actualCollisionOpenGapGate
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
    (start stop : ℝ)
    (startIn : r.realClockOrigin ≤ start)
    (stopIn : stop ≤ (associatedTransportTime data tau : ℝ) + r.realClockOrigin)
    (previous : ∀ index : Fin data.incidence.atomCount, index.val + 1 = count →
      r.absoluteClockAtomTimes (schedule.atomAt index) ≤ start)
    (next : ∀ index : Fin data.incidence.atomCount, index.val = count →
      stop ≤ r.absoluteClockAtomTimes (schedule.atomAt index)) :
    definition73ActualCollisionOpenGapGate epsilon start stop
      (fun line => r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) := by
  let phases : Definition73LinePhaseConfiguration d data.incidence :=
    fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges
        r.moleculeWellFormed.linePathWellFormed presentations count hcount line)
  change definition73ActualCollisionOpenGapGate epsilon start stop phases
  intro first second different actualContact inGap
  let contactTime := definition73ActualCollisionContactTime epsilon (phases first, phases second)
  have above : start < contactTime := inGap.1
  have below : contactTime < stop := inGap.2
  have nonnegative : 0 ≤ contactTime - r.realClockOrigin := by linarith
  let query : ℝ≥0 := ⟨contactTime - r.realClockOrigin, nonnegative⟩
  have clock : (query : ℝ) + r.realClockOrigin = contactTime := by
    change contactTime - r.realClockOrigin + r.realClockOrigin = contactTime
    exact sub_add_cancel _ _
  have queryIn : query ∈ associatedReductionTimeWindow data tau := by
    refine ⟨zero_le, ?_⟩
    change contactTime - r.realClockOrigin ≤ (associatedTransportTime data tau : ℝ)
    linarith
  have lower : ∀ index : Fin data.incidence.atomCount, index.val + 1 = count →
      (r.events.eventTime (schedule.atomAt index) : ℝ) < (query : ℝ) := by
    intro index atCount
    have bound := previous index atCount
    change (r.events.eventTime (schedule.atomAt index) : ℝ) + r.realClockOrigin ≤ start at bound
    change (r.events.eventTime (schedule.atomAt index) : ℝ) < contactTime - r.realClockOrigin
    linarith
  have upper : ∀ index : Fin data.incidence.atomCount, index.val = count →
      (query : ℝ) < (r.events.eventTime (schedule.atomAt index) : ℝ) := by
    intro index atCount
    have bound := next index atCount
    change stop ≤ (r.events.eventTime (schedule.atomAt index) : ℝ) + r.realClockOrigin at bound
    change contactTime - r.realClockOrigin < (r.events.eventTime (schedule.atomAt index) : ℝ)
    linarith
  have excluded := certificate.associatedReduction_no_strictContact_at_openGap_frontier
    r schedule presentations monotone count hcount query queryIn lower upper
    first second different
  have contact := definition73ActualCollisionContactTime_spec epsilon
    (z := (phases first, phases second)) actualContact
  apply excluded
  simpa only [clock] using contact

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
