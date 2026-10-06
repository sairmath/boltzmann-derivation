module

public import Boltzmann.HardSphere.ClosedHistoryMaximalPieceTransport
public import Boltzmann.HardSphere.CanonicalCollisionWordClosedReduction
public import Boltzmann.HardSphere.ClosedHistoryCollisionEventGraph
public import Boltzmann.Molecule.HistoryFreeContinuationAdmissibility

/-!
# The actual closed reduction on the original certified trajectory

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, Definition 3.22 and Remark 3.24, printed pages 27--33.
At a positive layer-grid query with no actual terminal collision, the
canonical strict collision word reduces the ORIGINAL certified trajectory,
not merely its incoming-history free continuation.

The generic transport below keeps the original GLOBAL maximal-piece
carriers, using a proved equivalence of their closed traces. Full terminal
phase continuity and endpoint noncollision are explicit in that adapter;
the actual certificate supplies both from its admissibility and the single
original terminal-noncollision premise. Collision clocks and physical
particle ownership are unchanged. No whole-future equality is asserted.

Every one of the original thirteen associated-reduction fields is derived.
O-atoms are empty in this actual C-only word; this is not a claim that the
physical trajectory has no incidental overlaps. Interior grid collisions
and zero-time collisions remain allowed. There is no supplied reduction,
piece equivalence, strict-domain, contact-matching, oracle-identification,
measurability or Proposition 7.5 assumption or conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma delta : RawTrajectory d N} {tau : ℝ≥0}
  (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
  (history : TrajectoryPrefixEquivalent (associatedTransportTime data tau) gamma delta)
  (sourceContinuous : ∀ particle : Fin N,
    ContinuousAt (fun time => gamma time particle) (associatedTransportTime data tau))
  (targetContinuous : ∀ particle : Fin N,
    ContinuousAt (fun time => delta time particle) (associatedTransportTime data tau))
  (noSource : ¬ CollisionAt epsilon gamma (associatedTransportTime data tau))
  (noTarget : ¬ CollisionAt epsilon delta (associatedTransportTime data tau))
  (noOverlapAtoms : IsEmpty data.incidence.OverlapAtom)
  (targetAdmissible : AdmissibleTrajectoryOn epsilon delta
    (associatedReductionTimeWindow data tau))

/-- Transfer a C-only full reduction along an equal closed history. The
global-piece equivalence is constructed, never an additional premise. -/
def transportClosedHistoryOfNoOverlapAtoms :
    AssociatedTopologicalReduction data epsilon delta tau where
  dimension_at_least_two := reduction.dimension_at_least_two
  lowestLayerPositive := reduction.lowestLayerPositive
  epsilon_pos := reduction.epsilon_pos
  tau_pos := reduction.tau_pos
  moleculeWellFormed := reduction.moleculeWellFormed
  trajectoryAdmissible := targetAdmissible
  segmentPieceEquiv := reduction.segmentPieceEquiv.trans
    (history.maximalPieceEquiv sourceContinuous targetContinuous)
  events :=
    { eventTime := reduction.events.eventTime
      collisionEquiv := reduction.events.collisionEquiv.trans
        (history.closedCollisionOccurrenceEquiv_of_not_terminalCollision
          epsilon noSource noTarget)
      overlapEmbedding :=
        { toFun := fun atom => (noOverlapAtoms.false atom).elim
          inj' := fun atom => (noOverlapAtoms.false atom).elim }
      collision_time := reduction.events.collision_time
      overlap_time := fun atom => (noOverlapAtoms.false atom).elim }
  collision_incidence := by
    intro atom segment side incidence
    have touches := reduction.collision_incidence atom segment side incidence
    have before : (reduction.events.collisionEquiv atom).time <
        associatedTransportTime data tau := by
      apply lt_of_le_of_ne (reduction.events.collisionEquiv atom).time_mem_window.2
      intro equal
      exact noSource (equal ▸ (reduction.events.collisionEquiv atom).collisionAt)
    change
      (history.maximalPieceEquiv sourceContinuous targetContinuous
        (reduction.segmentPieceEquiv segment)).1.ApproachesTimeFromSide side
          (reduction.events.collisionEquiv atom).time ∧
      ParticleParticipatesInCollisionAt epsilon delta
        (reduction.events.collisionEquiv atom).time
        (history.maximalPieceEquiv sourceContinuous targetContinuous
          (reduction.segmentPieceEquiv segment)).1.particle
    constructor
    · exact (history.maximalPieceEquiv_approachesTimeFromSide_iff
        sourceContinuous targetContinuous (reduction.segmentPieceEquiv segment)
        side (reduction.events.collisionEquiv atom).time before).mpr touches.1
    · rw [history.maximalPieceEquiv_particle]
      obtain ⟨other, normal, actual⟩ := touches.2
      exact ⟨other, normal,
        (history.collisionAtPair_iff_of_lt before epsilon
          (reduction.segmentPieceEquiv segment).1.particle other normal).mp actual⟩
  overlap_incidence := fun atom => (noOverlapAtoms.false atom).elim
  parent_time_order := reduction.parent_time_order
  sameLine_sameParticle := by
    intro first second sameLine
    change
      (history.maximalPieceEquiv sourceContinuous targetContinuous
        (reduction.segmentPieceEquiv first)).1.particle =
      (history.maximalPieceEquiv sourceContinuous targetContinuous
        (reduction.segmentPieceEquiv second)).1.particle
    rw [history.maximalPieceEquiv_particle, history.maximalPieceEquiv_particle]
    exact reduction.sameLine_sameParticle first second sameLine
  layer_time := reduction.layer_time

/-- All original event clocks, hence all original closed layer windows,
remain literal under transport. -/
theorem transportClosedHistoryOfNoOverlapAtoms_eventTime
    (atom : data.incidence.Atom) :
    (reduction.transportClosedHistoryOfNoOverlapAtoms history sourceContinuous
      targetContinuous noSource noTarget noOverlapAtoms targetAdmissible).events.eventTime atom =
      reduction.events.eventTime atom := rfl

/-- The actual physical particle of each original segment is preserved. -/
theorem transportClosedHistoryOfNoOverlapAtoms_particle
    (segment : data.incidence.MaximalOvSegment) :
    ((reduction.transportClosedHistoryOfNoOverlapAtoms history sourceContinuous
      targetContinuous noSource noTarget noOverlapAtoms targetAdmissible).segmentPieceEquiv
        segment).1.particle = (reduction.segmentPieceEquiv segment).1.particle :=
  history.maximalPieceEquiv_particle sourceContinuous targetContinuous _

/-- Equality is asserted for closed-window traces, not global future sets. -/
theorem transportClosedHistoryOfNoOverlapAtoms_times_inter_closedWindow
    (segment : data.incidence.MaximalOvSegment) :
    ((reduction.transportClosedHistoryOfNoOverlapAtoms history sourceContinuous
      targetContinuous noSource noTarget noOverlapAtoms targetAdmissible).segmentPieceEquiv
        segment).1.times ∩ Set.Icc 0 (associatedTransportTime data tau) =
      (reduction.segmentPieceEquiv segment).1.times ∩
        Set.Icc 0 (associatedTransportTime data tau) :=
  history.maximalPieceEquiv_times_inter_closedWindow sourceContinuous targetContinuous _

end

end Boltzmann.Molecule.AssociatedTopologicalReduction

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

private theorem continuousAt_all_particles_of_noCollision
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {time : ℝ≥0}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (noCollision : ¬ HardSphere.CollisionAt epsilon gamma time) (particle : Fin N) :
    ContinuousAt (fun query => gamma query particle) time := by
  apply admissible.continuousAt_particle_of_not_particleCollisionAt
  rintro ⟨other, normal, collision⟩
  exact noCollision ⟨particle, other, normal, collision⟩

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
  {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryAtGrid : query = (ell : ℝ≥0) * tau.1)
  (noTerminalCollision : ¬ HardSphere.CollisionAt epsilon certificate.trajectory query)

/-- At the literal layer-grid horizon without a terminal collision, the
actual canonical word reduces the ORIGINAL full certified trajectory. -/
def strictPastCollisionWordOriginalReduction :
    AssociatedTopologicalReduction
      (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryAtGrid.le)
      epsilon certificate.trajectory tau.1 := by
  let data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryAtGrid.le
  let continuation := historyFreeContinuation (restrictTrajectory certificate.trajectory query)
  have horizon : associatedTransportTime data tau.1 = query :=
    (regular.strictPastCollisionWordMoleculeData_associatedTransportTime
      ell ellPositive tau queryAtGrid.le).trans queryAtGrid.symm
  have history : TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
      continuation certificate.trajectory := by
    rw [horizon]
    exact restrictTrajectory_historyFreeContinuation
      (restrictTrajectory certificate.trajectory query)
  have noSource : ¬ HardSphere.CollisionAt epsilon continuation (associatedTransportTime data tau.1) := by
    rw [horizon]
    intro collision
    exact (lt_irrefl query)
      ((collisionAt_historyFreeContinuation_iff certificate.admissible query query).mp collision).1
  have noTarget : ¬ HardSphere.CollisionAt epsilon certificate.trajectory
      (associatedTransportTime data tau.1) := by
    rw [horizon]
    exact noTerminalCollision
  exact (certificate.strictPastCollisionWordClosedReduction
    regular ell ellPositive tau queryAtGrid.le).transportClosedHistoryOfNoOverlapAtoms
      history
      (continuousAt_all_particles_of_noCollision
        (admissibleTrajectory_historyFreeContinuation certificate.admissible query) noSource)
      (continuousAt_all_particles_of_noCollision certificate.admissible noTarget)
      noSource noTarget
      (regular.strictPastCollisionWordMoleculeData_overlapAtom_isEmpty
        ell ellPositive tau queryAtGrid.le)
      (admissibleTrajectoryOn_of_admissibleTrajectory certificate.admissible
        certificate.freeFlightTrajectory (associatedReductionTimeWindow data tau.1))

/-- The actual original-trajectory reduction has the canonical actual
strict-past occurrence clock, without relabeling or moving a boundary. -/
theorem strictPastCollisionWordOriginalReduction_eventTime
    (atom : (regular.strictPastCollisionWordMoleculeData
      ell ellPositive tau queryAtGrid.le).incidence.Atom) :
    (certificate.strictPastCollisionWordOriginalReduction regular ell ellPositive tau
      queryAtGrid noTerminalCollision).events.eventTime atom =
      regular.strictPastCollisionWordAtomTime atom :=
  certificate.strictPastCollisionWordClosedReduction_eventTime
    regular ell ellPositive tau queryAtGrid.le atom

/-- Original physical ownership is the same as in the already constructed
continuation reduction, although their unrestricted futures may differ. -/
theorem strictPastCollisionWordOriginalReduction_particle
    (segment : (regular.strictPastCollisionWordMoleculeData
      ell ellPositive tau queryAtGrid.le).incidence.MaximalOvSegment) :
    ((certificate.strictPastCollisionWordOriginalReduction regular ell ellPositive tau
      queryAtGrid noTerminalCollision).segmentPieceEquiv segment).1.particle =
      ((certificate.strictPastCollisionWordClosedReduction regular ell ellPositive tau
        queryAtGrid.le).segmentPieceEquiv segment).1.particle := by
  unfold strictPastCollisionWordOriginalReduction
  apply AssociatedTopologicalReduction.transportClosedHistoryOfNoOverlapAtoms_particle

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
