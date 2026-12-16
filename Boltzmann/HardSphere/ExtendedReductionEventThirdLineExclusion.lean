module

public import Boltzmann.Molecule.ActualSelectedTimeThirdLineNullity
public import Boltzmann.HardSphere.ExtendedReductionEventUpdateRigidity

/-!
# Actual event positions inherit the frontier's third-line exclusion

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
At an actual E-event, the selected contact time of its original bottom
pair is exactly the actual absolute event clock. The strict-past physical
reader therefore transports the literal third-line exclusion from the
incoming frontier to the actual physical positions at that event.

The given weak chronological schedule becomes strict using the actual
E-certificate's event-time injectivity. Original particle labels, both
active ports, the third original line, and the incoming event convention
are retained. No extra contact exclusion is deduced from finite counts:
the frontier exclusion is an explicit premise here. Its uniform AE
derivation for all actual reductions is a separate theorem.

No outgoing lower-endpoint regularity, general history existence,
all-trajectory separation, or selected-flow uniqueness is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- A genuine incoming-frontier exclusion implies literal physical
noncontact of a third line at the SAME actual event and with the SAME
active participant. The time and position readers are derived. -/
theorem associatedReduction_noThirdContact_at_event_of_frontier
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (index : Fin data.incidence.atomCount)
    (third : data.incidence.Line) (chooseFirst : Bool) :
    let presentation := presentations (schedule.atomAt index)
    let first := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
    let second := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
    let previous := fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges
        r.moleculeWellFormed.linePathWellFormed presentations
        index.val (Nat.le_of_lt index.isLt) line)
    previous ∉ definition73SelectedTimeThirdLineContactSet
      epsilon first second third chooseFirst →
    dist (certificate.trajectory (r.events.eventTime (schedule.atomAt index))
      (r.lineParticleEquiv third)).1
      (certificate.trajectory (r.events.eventTime (schedule.atomAt index))
        (r.lineParticleEquiv (if chooseFirst then first else second))).1 ≠ epsilon := by
  classical
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let previous : Definition73LinePhaseConfiguration d data.incidence := fun line =>
    r.absoluteClockEdgePhase (schedule.definition73ScheduledFrontierEdges
      hpath presentations index.val (Nat.le_of_lt index.isLt) line)
  let first := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
  let second := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
  let time := r.events.eventTime atom
  change previous ∉ definition73SelectedTimeThirdLineContactSet
      epsilon first second third chooseFirst →
    dist (certificate.trajectory time (r.lineParticleEquiv third)).1
      (certificate.trajectory time
        (r.lineParticleEquiv (if chooseFirst then first else second))).1 ≠ epsilon
  intro outside contact
  have hC : data.incidence.atomKind atom = .C :=
    certificate.associatedReduction_isCMolecule r atom
  have clockInjective : Function.Injective
      (fun other => (r.events.eventTime (schedule.atomAt other) : ℝ)) := by
    intro left right equal
    apply schedule.atomAt.injective
    exact certificate.associatedReduction_eventTime_injective r (NNReal.coe_injective equal)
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
  have incoming : (previous first, previous second) =
      presentation.incomingPhasePair r.absoluteClockEdgePhase := by
    apply Prod.ext
    · exact congrArg r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
          presentation.bottomFirst presentation.bottomFirst_mem)
    · exact congrArg r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
          presentation.bottomSecond presentation.bottomSecond_mem)
  have strict := r.absoluteClock_incomingTime_of_C presentation hC
  have radius := (r.absoluteClock_separationNorm_and_incomingCoefficient presentation).1
  rw [← incoming] at strict radius
  have selected : definition73ActualCollisionContactTime epsilon
      (previous first, previous second) = r.absoluteClockAtomTimes atom :=
    definition73ActualCollisionContactTime_eq_of_contact epsilon
      (previous first, previous second) strict radius
  have reader (line : data.incidence.Line) :
      certificate.trajectory time (r.lineParticleEquiv line) =
        Kinetic.freeTransport (r.absoluteClockAtomTimes atom) (previous line) :=
    r.physicalQuery_eq_freeTransport_scheduledFrontier schedule presentations
      index.val (Nat.le_of_lt index.isLt) time window cut line
  have activeReader :
      certificate.trajectory time
          (r.lineParticleEquiv (if chooseFirst then first else second)) =
        Kinetic.freeTransport (r.absoluteClockAtomTimes atom)
          (if chooseFirst then previous first else previous second) := by
    cases chooseFirst
    · exact reader second
    · exact reader first
  apply outside
  change dist
      (Kinetic.freeTransport (definition73ActualCollisionContactTime epsilon
        (previous first, previous second)) (previous third)).1
      (Kinetic.freeTransport (definition73ActualCollisionContactTime epsilon
        (previous first, previous second))
        (if chooseFirst then previous first else previous second)).1 = epsilon
  rw [selected]
  rw [reader third, activeReader] at contact
  exact contact

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
