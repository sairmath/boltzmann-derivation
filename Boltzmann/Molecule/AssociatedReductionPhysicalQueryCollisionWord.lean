module

public import Boltzmann.Molecule.AssociatedReductionBoundedCollisionWord
public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage

/-!
# Atom-count bounded collision words at actual physical queries

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24 and Appendix A, printed pages 27--28, 32--33 and 187.
An actual normalized reduction supplies the original event times, strict
parent order, line labeling and absolute clock. The weak chronological
schedule has an exact prefix of atoms STRICTLY before the chosen query.
Its frontier reads the actual trajectory at that query, including both
closed endpoints and the incoming phase at any event-time equality.

The actual prefix construction supplies a word whose length is bounded
by that prefix count, hence by the original atom count. Its source and
output are expressed using the SAME literal physical line/clock charts.
No bounded-word assertion is inferred from unbounded reachability, and no
regularity, event-time injectivity, endpoint exclusion, selected-flow or
new positivity premise is imposed. Positivity is taken from the actual
reduction certificate. Physical supported-fiber finiteness and operator
summability are separate consequences, not conclusions of this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

/-- At every query in the ORIGINAL closed window, the literal physical
initial/query charts of the SAME actual reduction are connected by an
admissible actual collision word of length at most the original atom count.
Atoms at the query remain incoming and are not included in the prefix. -/
theorem absoluteClock_physicalQuery_boundedCollisionWord
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau) :
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ data.incidence.atomCount ∧
      definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv r.realClockOrigin (gamma 0) ∈
        (definition73ActualCollisionWordBranch r.epsilon_pos word).source ∧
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
  obtain ⟨schedule, _monotone, count, bounded, cut⟩ :=
    RawIncidence.exists_definition73ChronologicalStrictPastPrefix times order (query : ℝ)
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
  obtain ⟨word, lengthBound, member, output⟩ :=
    r.absoluteClock_frontier_boundedCollisionWord r.epsilon_pos
      schedule presentations count bounded
  rw [r.absoluteBottom_eq_physicalLineClock] at member output
  exact ⟨word, Nat.le_trans lengthBound bounded, member, queryChart.trans output⟩

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
