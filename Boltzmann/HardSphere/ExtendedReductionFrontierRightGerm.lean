module

public import Boltzmann.HardSphere.ExtendedReductionEventCompleteness
public import Boltzmann.Molecule.AssociatedReductionStrictPastFrontierReader
public import Boltzmann.Molecule.AssociatedReductionCollisionContact

/-!
# The actual E post-event frontier is the genuine outgoing right limit

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
The original trajectory value at a collision is INCOMING. This module
identifies the literal scheduled successor frontier with its OUTGOING
right limit, without replacing that original path value.

For the displayed pair, the actual collision/contact bridge and the proved
top-edge serial law give the global right limit. Every other particle has
continuous velocity by the actual exactly-two-discontinuities law, and
continuous position by the SAME E-certificate's global admissibility. This
argument remains valid when the event is the terminal point of the local
reduction window: it does not posit a later query inside that window.

Weak chronology plus the proved actual E event-time injectivity supplies
the strict-past cut at the event. The actual incoming frontier reader and
the literal two-edge successor update then give the complete original-line
phase tuple limit in the reduction's OWN physical labels and absolute
clock. No right-germ, phase alignment, strict window, separation, E/O
comparison, governed-word converse or measurable branch partition is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Filter Set
open scoped NNReal Topology

noncomputable section

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

/-- The literal top-edge absolute phases of an actual C-atom, transported
to its SAME absolute event time, are the genuine outgoing physical pair
limit. This keeps the arbitrary original physical particle count and uses
the actual represented bottom-piece particles, without label alignment. -/
theorem hasOutgoingPhasePairAt_absoluteClock_topPair
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d N}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (hC : data.incidence.atomKind atom = .C) :
    HardSphere.HasOutgoingPhasePairAt gamma
      (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomFirst))).1.particle
      (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomSecond))).1.particle
      (r.events.eventTime atom)
      (Kinetic.freeTransport (r.absoluteClockAtomTimes atom)
        (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topFirst)),
       Kinetic.freeTransport (r.absoluteClockAtomTimes atom)
        (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topSecond))) := by
  obtain ⟨_normal, collision, bridge⟩ :=
    r.exists_collisionContactBridge_localClock presentation hC
  have clock := congrArg₂ Prod.mk
    (r.freeTransport_absoluteClockEdgePhase
      (data.incidence.portEdge presentation.topFirst) (r.events.eventTime atom : ℝ))
    (r.freeTransport_absoluteClockEdgePhase
      (data.incidence.portEdge presentation.topSecond) (r.events.eventTime atom : ℝ))
  have serial := congrArg
    (fun phases : PhasePoint d × PhasePoint d =>
      (Kinetic.freeTransport (r.events.eventTime atom : ℝ) phases.1,
       Kinetic.freeTransport (r.events.eventTime atom : ℝ) phases.2))
    (r.localClockEdgePhase_topPair_eq_collisionSerialOutput presentation hC)
  change HardSphere.HasOutgoingPhasePairAt _ _ _ _
    (Kinetic.freeTransport ((r.events.eventTime atom : ℝ) + r.realClockOrigin)
        (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topFirst)),
     Kinetic.freeTransport ((r.events.eventTime atom : ℝ) + r.realClockOrigin)
        (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topSecond)))
  rw [clock.trans serial]
  exact bridge.collisionOutput_hasOutgoingPhasePairAt collision

end Boltzmann.Molecule.AssociatedTopologicalReduction

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule

/-- At each actual E-event of a weak chronological schedule, the SAME
trajectory has the literal scheduled POST-event frontier as its full
outgoing right limit, expressed in its OWN line labels and absolute clock.
The incoming path value is unchanged, including at a terminal-window event.
The only supplied order is weak chronology; the exact strict-past cut is
derived using actual E event-time injectivity. -/
theorem associatedReduction_scheduledPostFrontier_rightGerm
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (index : Fin data.incidence.atomCount) :
    Tendsto
      (fun query : ℝ≥0 => fun line : data.incidence.Line =>
        certificate.trajectory query (r.lineParticleEquiv line))
      (𝓝[Ioi (r.events.eventTime (schedule.atomAt index))]
        (r.events.eventTime (schedule.atomAt index)))
      (𝓝 (fun line =>
        Kinetic.freeTransport (r.absoluteClockAtomTimes (schedule.atomAt index))
          (r.absoluteClockEdgePhase
            (schedule.definition73ScheduledFrontierEdges
              r.moleculeWellFormed.linePathWellFormed presentations
              (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)))) := by
  classical
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let first := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
  let second := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
  let time := r.events.eventTime atom
  let hpath := r.moleculeWellFormed.linePathWellFormed
  have hC : data.incidence.atomKind atom = .C :=
    certificate.associatedReduction_isCMolecule r atom
  have clockInjective : Function.Injective
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)) := by
    intro firstIndex secondIndex equal
    apply schedule.atomAt.injective
    exact certificate.associatedReduction_eventTime_injective r
      (NNReal.coe_injective equal)
  have strictlyChronological := monotone.strictMono_of_injective clockInjective
  have cut : ∀ other, (schedule.indexOf other).val < index.val ↔
      (r.events.eventTime other : ℝ) < (time : ℝ) := by
    intro other
    change schedule.indexOf other < index ↔
      (r.events.eventTime other : ℝ) < (r.events.eventTime (schedule.atomAt index) : ℝ)
    simpa only [schedule.atomAt_indexOf] using
      (strictlyChronological.lt_iff_lt
        (a := schedule.indexOf other) (b := index)).symm
  have window : time ∈ associatedReductionTimeWindow data tau := by
    change r.events.eventTime atom ∈ associatedReductionTimeWindow data tau
    rw [r.events.collision_time ⟨atom, hC⟩]
    exact (r.events.collisionEquiv ⟨atom, hC⟩).time_mem_window
  have firstOwner : (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomFirst))).1.particle =
      r.lineParticleEquiv first :=
    r.segmentPiece_particle_eq_lineParticle (data.incidence.portEdge presentation.bottomFirst)
  have secondOwner : (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomSecond))).1.particle =
      r.lineParticleEquiv second :=
    r.segmentPiece_particle_eq_lineParticle (data.incidence.portEdge presentation.bottomSecond)
  have pairLimit : Tendsto
      (fun query : ℝ≥0 => (certificate.trajectory query (r.lineParticleEquiv first),
        certificate.trajectory query (r.lineParticleEquiv second)))
      (𝓝[Ioi time] time)
      (𝓝 (Kinetic.freeTransport (r.absoluteClockAtomTimes atom)
          (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topFirst)),
        Kinetic.freeTransport (r.absoluteClockAtomTimes atom)
          (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topSecond)))) := by
    simpa only [HasOutgoingPhasePairAt, firstOwner, secondOwner] using
      r.hasOutgoingPhasePairAt_absoluteClock_topPair presentation hC
  obtain ⟨_normal, collision⟩ :=
    r.exists_collisionAtPair_incomingPieceParticles presentation hC
  have bystanderLimit (line : data.incidence.Line)
      (notFirst : line ≠ first) (notSecond : line ≠ second) :
      Tendsto (fun query => certificate.trajectory query (r.lineParticleEquiv line))
        (𝓝[Ioi time] time) (𝓝 (certificate.trajectory time (r.lineParticleEquiv line))) := by
    have velocityContinuous : VelocityContinuousAt certificate.trajectory
        (r.lineParticleEquiv line) time := by
      by_contra discontinuous
      rcases (collision.discontinuities.only (r.lineParticleEquiv line)).mp discontinuous
          with equalFirst | equalSecond
      · exact notFirst (r.lineParticleEquiv.injective (equalFirst.trans firstOwner))
      · exact notSecond (r.lineParticleEquiv.injective (equalSecond.trans secondOwner))
    have positionLimit : Tendsto
        (trajectoryPosition certificate.trajectory (r.lineParticleEquiv line))
        (𝓝[Ioi time] time)
        (𝓝 (trajectoryPosition certificate.trajectory (r.lineParticleEquiv line) time)) :=
      (certificate.admissible.positionContinuous
        (r.lineParticleEquiv line)).continuousAt.continuousWithinAt.tendsto
    have velocityLimit : Tendsto
        (trajectoryVelocity certificate.trajectory (r.lineParticleEquiv line))
        (𝓝[Ioi time] time)
        (𝓝 (trajectoryVelocity certificate.trajectory (r.lineParticleEquiv line) time)) :=
      velocityContinuous.continuousWithinAt.tendsto
    simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
      Boltzmann.velocity, Prod.mk.eta] using positionLimit.prodMk_nhds velocityLimit
  have successor : schedule.definition73ScheduledFrontierEdges hpath presentations
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) =
      Function.update
        (Function.update
          (schedule.definition73ScheduledFrontierEdges hpath presentations index.val
            (Nat.le_of_lt index.isLt))
          first (data.incidence.portEdge presentation.topFirst))
        second (data.incidence.portEdge presentation.topSecond) := by
    exact schedule.definition73ScheduledFrontierEdges_succ
      hpath presentations index.val (Nat.succ_le_of_lt index.isLt)
  apply tendsto_pi_nhds.mpr
  intro line
  change Tendsto (fun query => certificate.trajectory query (r.lineParticleEquiv line))
    (𝓝[Ioi time] time)
    (𝓝 (Kinetic.freeTransport (r.absoluteClockAtomTimes atom)
      (r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges hpath presentations
          (index.val + 1) (Nat.succ_le_of_lt index.isLt) line))))
  rw [successor]
  by_cases isSecond : line = second
  · subst line
    rw [Function.update_self]
    exact pairLimit.snd_nhds
  · rw [Function.update_of_ne isSecond]
    by_cases isFirst : line = first
    · subst line
      rw [Function.update_self]
      exact pairLimit.fst_nhds
    · rw [Function.update_of_ne isFirst]
      have incoming := r.physicalQuery_eq_freeTransport_scheduledFrontier
        schedule presentations index.val (Nat.le_of_lt index.isLt) time window cut line
      have outgoing := bystanderLimit line isFirst isSecond
      rw [incoming] at outgoing
      exact outgoing

end Boltzmann.HardSphere.ExtendedDynamicsCertificate

end
