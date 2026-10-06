module

public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage

/-!
# The actual physical query reader at a literal strict-past frontier

Locked source: arXiv:2408.07818v3, Definitions 3.5, 3.7--3.8 and
Remark 3.24, printed pages 27--28 and 33. A supplied genuine atom
linearization and its actual branch presentations determine the original
line frontier. If its prefix consists precisely of the actual events
STRICTLY before an original closed-window query, that frontier reads the
actual trajectory at the query. The physical chart keeps the reduction's
OWN line labeling and the SAME absolute clock origin.

The phase equality is derived from the actual edge-time cells, the proved
assembled-trajectory recovery and the free-transport clock identity; it is
not an additional alignment premise. The neighboring-time corollary derives
the cut from a weak chronological schedule. Its last visited event must be
strictly earlier, while its next event may equal the query and remains
incoming. Missing neighbors at zero/full prefixes are vacuous, including
the empty atom carrier. No time injectivity, regular-contact assumption,
strict window, governing rule or selected-flow statement is imposed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Classical Set
open scoped NNReal

noncomputable section

variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
  {gamma : HardSphere.RawTrajectory d data.incidence.lineCount}

/-- Each actual particle at the query is free transport of its ORIGINAL
scheduled frontier phase. The exact strict-past cut includes no query-time
atom, as required by the source's incoming convention. -/
theorem physicalQuery_eq_freeTransport_scheduledFrontier
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (cut : ∀ atom, (schedule.indexOf atom).val < count ↔
      (r.events.eventTime atom : ℝ) < (query : ℝ))
    (line : data.incidence.Line) :
    gamma query (r.lineParticleEquiv line) =
      Kinetic.freeTransport ((query : ℝ) + r.realClockOrigin)
        (r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) := by
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let times : Definition73RealAtomTimes data.incidence :=
    fun atom => (r.events.eventTime atom : ℝ)
  have order : ∀ parent child, data.incidence.Parent parent child →
      times child < times parent := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
  let edge := schedule.definition73ScheduledFrontierEdges
    hpath presentations count hcount line
  have cell := schedule.definition73ScheduledFrontierEdges_mem_edgeTimeCell
    hpath presentations times query count hcount cut line
  have recovered := congrFun
    (r.eqOn_definition73AssembledTrajectory_localClock queryIn)
    (r.lineParticleEquiv line)
  have assembled := hpath.definition73AssembledTrajectory_of_mem_edgeTimeCell
    r.lineParticleEquiv r.localClockEdgePhase times order edge query cell
  have owner : data.incidence.lineOfEdge edge = line :=
    schedule.lineOfEdge_definition73ScheduledFrontierEdges
      hpath presentations count hcount line
  rw [owner] at assembled
  exact recovered.trans
    (assembled.trans (r.freeTransport_absoluteClockEdgePhase edge (query : ℝ)).symm)

/-- On the complete ORIGINAL line carrier, the actual physical query chart
is the literal scheduled frontier. Both the label bijection and the clock
are those of this SAME actual reduction. -/
theorem absoluteClock_physicalQuery_eq_scheduledFrontier
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (cut : ∀ atom, (schedule.indexOf atom).val < count ↔
      (r.events.eventTime atom : ℝ) < (query : ℝ)) :
    definition73PhysicalLineClockMeasurableEquiv
        r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin) (gamma query) =
      (fun line => r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) := by
  funext line
  rw [definition73PhysicalLineClockMeasurableEquiv_apply,
    r.physicalQuery_eq_freeTransport_scheduledFrontier
      schedule presentations count hcount query queryIn cut line,
    ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]

/-- Weak chronology and the two literal neighboring event inequalities
derive the complete strict-past cut. The right inequality is NONSTRICT,
so equality with the first unvisited event retains its incoming state.
The quantified neighbor conditions also cover empty and full prefixes. -/
theorem strictPastCut_of_chronological_neighbors
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount) (query : ℝ≥0)
    (lower : ∀ index : Fin data.incidence.atomCount, index.val + 1 = count →
      (r.events.eventTime (schedule.atomAt index) : ℝ) < (query : ℝ))
    (upper : ∀ index : Fin data.incidence.atomCount, index.val = count →
      (query : ℝ) ≤ (r.events.eventTime (schedule.atomAt index) : ℝ)) :
    ∀ atom, (schedule.indexOf atom).val < count ↔
      (r.events.eventTime atom : ℝ) < (query : ℝ) := by
  intro atom
  constructor
  · intro visited
    let previous : Fin data.incidence.atomCount := ⟨count - 1, by omega⟩
    have previousIndex : previous.val + 1 = count := by
      dsimp only [previous]
      omega
    have indexBefore : schedule.indexOf atom ≤ previous := by
      change (schedule.indexOf atom).val ≤ count - 1
      omega
    have timeBefore : (r.events.eventTime atom : ℝ) ≤
        (r.events.eventTime (schedule.atomAt previous) : ℝ) := by
      simpa only [schedule.atomAt_indexOf] using monotone indexBefore
    exact timeBefore.trans_lt (lower previous previousIndex)
  · intro before
    by_contra notVisited
    have indexAfter : count ≤ (schedule.indexOf atom).val := Nat.le_of_not_gt notVisited
    let next : Fin data.incidence.atomCount :=
      ⟨count, Nat.lt_of_le_of_lt indexAfter (schedule.indexOf atom).isLt⟩
    have timeAfter : (r.events.eventTime (schedule.atomAt next) : ℝ) ≤
        (r.events.eventTime atom : ℝ) := by
      simpa only [schedule.atomAt_indexOf] using
        monotone (show next ≤ schedule.indexOf atom from indexAfter)
    exact (not_le_of_gt before) ((upper next rfl).trans timeAfter)

/-- The actual query chart is the same frontier throughout the literal
neighboring-time gap, with the next event included only as an INCOMING
endpoint. Chronology and the two neighbor inequalities supply the cut;
no independent trajectory or phase compatibility is assumed. -/
theorem absoluteClock_physicalQuery_eq_scheduledFrontier_of_chronological_neighbors
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (lower : ∀ index : Fin data.incidence.atomCount, index.val + 1 = count →
      (r.events.eventTime (schedule.atomAt index) : ℝ) < (query : ℝ))
    (upper : ∀ index : Fin data.incidence.atomCount, index.val = count →
      (query : ℝ) ≤ (r.events.eventTime (schedule.atomAt index) : ℝ)) :
    definition73PhysicalLineClockMeasurableEquiv
        r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin) (gamma query) =
      (fun line => r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) :=
  r.absoluteClock_physicalQuery_eq_scheduledFrontier schedule presentations count hcount query
    queryIn (r.strictPastCut_of_chronological_neighbors schedule monotone count hcount query lower upper)

end

end Boltzmann.Molecule.AssociatedTopologicalReduction
