module

public import Boltzmann.HardSphere.ExtendedReductionCollisionPairRigidity
public import Boltzmann.HardSphere.ExtendedReductionFrontierContactExclusion
public import Boltzmann.Molecule.AssociatedReductionBoundedCollisionWord
public import Boltzmann.Molecule.ActualCollisionOrientationInvariance

/-!
# Exact local determinism at an actual E-frontier event

Locked source: arXiv:2408.07818v3, equation (1.14), Definitions 3.7--3.8
and 4.1, Remark 4.2 and Appendix A, printed pages 6, 27--28, 35 and 186--188.
At the incoming frontier of an actual E-event, ANY genuine strict-contact
branch whose selected time is that event has exactly the original successor
frontier as its output. The supplied time equality compares two actual
clocks; pair, normal and outgoing-state alignment are NOT premises.

The original physical frontier reader, E collision trigger and exactly-two
velocity discontinuities derive pair equality up to swap. The actual
orientation-invariance theorem removes that swap without relabeling the
whole configuration. The original top-edge serial law supplies the output.
All complementary lines remain literal. This is one-event determinism,
not uniqueness of arbitrary trajectories, a governed-word converse, or a
measurable/disjoint selected-flow partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- At the SAME actual E-event, any genuine selected-time pair branch on
the actual incoming frontier produces its literal successor frontier.
Pair and outgoing-state agreement follow from the certificate itself. -/
theorem associatedReduction_actualCollisionMap_eq_scheduledPostFrontier
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (monotone : Monotone
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
    (index : Fin data.incidence.atomCount)
    (first second : data.incidence.Line) (different : first ≠ second) :
    let previous := fun line => r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges
        r.moleculeWellFormed.linePathWellFormed presentations
        index.val (Nat.le_of_lt index.isLt) line)
    (previous first, previous second) ∈ definition73StrictIncomingContactDomain epsilon →
    definition73ActualCollisionContactTime epsilon (previous first, previous second) =
      r.absoluteClockAtomTimes (schedule.atomAt index) →
    definition73ActualTwoLineCollisionMap epsilon first second previous =
      (fun line => r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges
          r.moleculeWellFormed.linePathWellFormed presentations
          (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)) := by
  classical
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let previous : Definition73LinePhaseConfiguration d data.incidence := fun line =>
    r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges hpath presentations
        index.val (Nat.le_of_lt index.isLt) line)
  let next : Definition73LinePhaseConfiguration d data.incidence := fun line =>
    r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges hpath presentations
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) line)
  let left := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
  let right := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
  let time := r.events.eventTime atom
  change (previous first, previous second) ∈ definition73StrictIncomingContactDomain epsilon →
    definition73ActualCollisionContactTime epsilon (previous first, previous second) =
      r.absoluteClockAtomTimes atom →
    definition73ActualTwoLineCollisionMap epsilon first second previous = next
  intro member selected
  have hC : data.incidence.atomKind atom = .C :=
    certificate.associatedReduction_isCMolecule r atom
  have clockInjective : Function.Injective
      (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)) := by
    intro firstIndex secondIndex equal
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
  have contact := definition73ActualCollisionContactTime_spec epsilon
    (z := (previous first, previous second)) member
  rw [selected] at contact
  have physical : PrecollisionalAt epsilon certificate.trajectory time
      (r.lineParticleEquiv first) (r.lineParticleEquiv second)
      (definition73ContactNormal epsilon
        (r.absoluteClockAtomTimes atom, (previous first, previous second))) :=
    r.precollisionalAt_scheduledFrontier_of_strictContact schedule presentations
      index.val (Nat.le_of_lt index.isLt) time window cut first second different
      contact.1 contact.2
  have samePair : (first = left ∧ second = right) ∨
      (first = right ∧ second = left) :=
    certificate.associatedReduction_precollisional_lines_eq_or_swap r presentation physical
  have originalDifferent : left ≠ right := by
    let pair : data.incidence.BottomPortPair atom :=
      ⟨presentation.bottomFirst, presentation.bottomSecond,
        presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
    exact pair.lineOfPortEdge_ne hpath
  have incoming : (previous left, previous right) =
      presentation.incomingPhasePair r.absoluteClockEdgePhase := by
    apply Prod.ext
    · exact congrArg r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
          presentation.bottomFirst presentation.bottomFirst_mem)
    · exact congrArg r.absoluteClockEdgePhase
        (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
          presentation.bottomSecond presentation.bottomSecond_mem)
  have update : next = Function.update
      (Function.update previous left (presentation.outgoingPhasePair r.absoluteClockEdgePhase).1)
      right (presentation.outgoingPhasePair r.absoluteClockEdgePhase).2 := by
    change r.absoluteClockEdgePhase ∘
      (schedule.definition73ScheduledFrontierEdges hpath presentations
        (index.val + 1) (Nat.succ_le_of_lt index.isLt)) =
      Function.update
        (Function.update
          (r.absoluteClockEdgePhase ∘
            schedule.definition73ScheduledFrontierEdges hpath presentations
              index.val (Nat.le_of_lt index.isLt))
          left (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topFirst)))
        right (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topSecond))
    rw [schedule.definition73ScheduledFrontierEdges_succ,
      Function.comp_update, Function.comp_update]
  have strict := r.absoluteClock_incomingTime_of_C presentation hC
  have radius := (r.absoluteClock_separationNorm_and_incomingCoefficient presentation).1
  have serial : presentation.outgoingPhasePair r.absoluteClockEdgePhase =
      definition73SerialOutput .C epsilon
        (r.absoluteClockAtomTimes atom, (previous left, previous right)) := by
    rw [incoming]
    simpa only [hC, RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
      RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair] using
      r.absoluteClockEdgePhase_topPair_eq_serialOutput presentation
  rw [← incoming] at strict radius
  have actual : next = definition73ActualTwoLineCollisionMap epsilon left right previous := by
    unfold definition73ActualTwoLineCollisionMap
    rw [definition73ActualCollisionMap_eq_serialOutput epsilon
      (previous left, previous right) strict radius]
    rw [update, serial]
  rcases samePair with same | swapped
  · simpa only [same.1, same.2] using actual.symm
  · rw [swapped.1, swapped.2]
    exact (definition73ActualTwoLineCollisionMap_swap_of_mem epsilon left right
      originalDifferent ⟨r.absoluteClockAtomTimes atom, strict, radius⟩).trans actual.symm

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
