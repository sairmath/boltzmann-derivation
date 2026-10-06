module

public import Boltzmann.Molecule.ScheduledFrontierIndexCut
public import Boltzmann.Molecule.ChronologicalStrictPastPrefix
public import Boltzmann.Molecule.AssociatedReductionFiniteCollisionReachability
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery

/-!
# Genuine finite collision reachability at every actual closed-window query

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Definition 3.22,
Remark 3.24 and Appendix A, printed pages 27--28, 32--33 and 187.
An actual NORMALIZED reduction supplies its original local event times
and strict parent order. Their genuine weak chronological schedule has
an exact prefix of events STRICTLY before the requested physical query.
Its actual frontier edges lie in the original incoming-convention time
cells, so the existing trajectory recovery reads precisely their phases.

The actual physical query, pulled back by its unchanged absolute-clock
free transport and its own original line/particle equivalence, is therefore
reachable from the actual virtual bottom by finitely many genuine C steps.
This includes zero, the closed terminal endpoint, and queries equal to
event times. Those events remain incoming and unvisited. No strict-domain,
time-injectivity, regularity, AE, or finite-word premise is introduced.

The null-image corollary concerns these exact original-line virtual query
coordinates, simultaneously over every actual normalized reduction. It
does not yet transfer an arbitrary physical initial null set through the
reduction-dependent particle labeling, or claim unrestricted selected-flow
coverage, a prescribed-flow identity, or an integral-preservation law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

/-- The actual query on the ORIGINAL closed window, in its exact original
line coordinates and inverse absolute free-flight clock, is reached by
finite genuine C updates. Equality with an event time retains its incoming
phase, without a terminal-exclusion or genericity hypothesis. -/
theorem absoluteClock_physicalQuery_finiteCollisionReachability
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau) :
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
      (fun line => r.absoluteClockEdgePhase
        (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)
      (fun line => Kinetic.freeTransport (-((query : ℝ) + r.realClockOrigin))
        (gamma query (r.lineParticleEquiv line))) := by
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
  have virtualQuery :
      (fun line => Kinetic.freeTransport (-((query : ℝ) + r.realClockOrigin))
        (gamma query (r.lineParticleEquiv line))) =
      (fun line => r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          hpath presentations count bounded line)) := by
    funext line
    rw [queryReader, ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]
  rw [virtualQuery]
  exact r.absoluteClock_frontier_finiteCollisionReachability
    schedule presentations count bounded

end AssociatedTopologicalReduction

/-- The exact original-line virtual physical-query image of an arbitrary
outer-null bottom set is outer-null, over ALL actual normalized reductions.
The closed query and incoming endpoint convention are retained literally. -/
theorem volume_associatedReduction_absoluteQuery_image_eq_zero
    {data : MoleculeData} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (exceptional : Set (Definition73LinePhaseConfiguration d data.incidence))
    (hexceptional : volume exceptional = 0) :
    volume {output : Definition73LinePhaseConfiguration d data.incidence |
      ∃ (gamma : HardSphere.RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau),
        (fun line => r.absoluteClockEdgePhase
          (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) ∈ exceptional ∧
        output = (fun line =>
          Kinetic.freeTransport (-((query : ℝ) + r.realClockOrigin))
            (gamma query (r.lineParticleEquiv line)))} = 0 := by
  apply measure_mono_null (t :=
    {output : Definition73LinePhaseConfiguration d data.incidence |
      ∃ bottom ∈ exceptional,
        Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) bottom output}) ?_
    (volume_definition73ActualCollision_reflTransGen_image_eq_zero hd he exceptional hexceptional)
  rintro output ⟨gamma, r, exceptionalBottom, rfl⟩
  exact ⟨_, exceptionalBottom,
    r.absoluteClock_physicalQuery_finiteCollisionReachability query queryIn⟩

end

end Boltzmann.Molecule
