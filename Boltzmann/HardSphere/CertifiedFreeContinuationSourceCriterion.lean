module

public import Boltzmann.Molecule.HistoryFreeContinuationAdmissibility
public import Boltzmann.HardSphere.ActualCollisionFullOutgoingState
public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader
public import Boltzmann.HardSphere.RegularTrajectory
public import Mathlib.Data.Finset.Max

/-!
# Exact source criterion for an incoming-history free continuation

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7
and 3.15--3.17, Remark 3.16, and Appendix A, printed pages 27,
29--30 and 186--188. The governing property is unchanged and arbitrary.

The literal free continuation of an actual incoming-valued history agrees
with its certified trajectory through b precisely when every original
NON-STRICT pre-collision on that continuation in [a,b) is rejected by Pro.
The history supplied to Pro is the actual admissible history of this
explicit continuation. Its admissibility is proved by the existing source
construction; it is not assumed to be a globally Pro-certified trajectory.

Finite actual collision history on [0,b] supplies a first-event argument.
The left endpoint belongs to the rejection interval, so a collision there
is excluded by the criterion itself. The right endpoint is omitted, and
the value at b retains the paper's incoming convention even if b is an
actual collision. Grazing pre-collisions are not discarded or made strict.

This is only the empty-future-word source criterion. It constructs no
governing flow, repeated-collision trajectory, selected history oracle,
measurable branch partition, or full Definition 4.3 source converse.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Filter Set
open scoped NNReal Topology

noncomputable section

private theorem prefixEquivalent_freeContinuation_of_collisionFree
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {a b : ℝ≥0}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (noStart : ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory a) :
    TrajectoryPrefixEquivalent b certificate.trajectory
      (historyFreeContinuation (restrictTrajectory certificate.trajectory a)) := by
  have originalPrefix : TrajectoryPrefixEquivalent a certificate.trajectory
      (historyFreeContinuation (restrictTrajectory certificate.trajectory a)) :=
    (restrictTrajectory_historyFreeContinuation
      (restrictTrajectory certificate.trajectory a)).symm
  have outgoing : Tendsto certificate.trajectory (𝓝[Ioi a] a)
      (𝓝 (certificate.trajectory a)) :=
    (certificate.admissible.continuousAt_of_not_collisionAt noStart).continuousWithinAt.tendsto
  apply trajectoryPrefixEquivalent_iff.mpr
  intro time beforeEnd
  by_cases beforeStart : time ≤ a
  · exact (trajectoryPrefixEquivalent_iff.mp originalPrefix) time beforeStart
  · have afterStart : a < time := lt_of_not_ge beforeStart
    rw [certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
      interval outgoing ⟨afterStart, beforeEnd⟩]
    funext particle
    exact (historyFreeContinuation_apply_of_ge
      (restrictTrajectory certificate.trajectory a) afterStart.le particle).symm

/-- A literal incoming-history free continuation is the actual certified
prefix through b iff Pro rejects every original non-strict pre-collision
on that continuation in [a,b). No governing certificate for the constructed
continuation or alignment with its future is assumed. -/
theorem prefixEquivalent_historyFreeContinuation_iff_rejectsPrecollisions
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {a b : ℝ≥0} (before : a < b)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory b) :
    let continuation :=
      historyFreeContinuation (restrictTrajectory certificate.trajectory a)
    let continuationAdmissible :=
      admissibleTrajectory_historyFreeContinuation certificate.admissible a
    TrajectoryPrefixEquivalent b certificate.trajectory continuation ↔
      ∀ (time : ℝ≥0), time ∈ Ico a b →
        ∀ pair : DistinctParticlePair N,
          ParticlePairPrecollisionalAt epsilon continuation time pair →
            Pro time
              (admissibleHistoryOfTrajectory continuation continuationAdmissible time)
              pair = false := by
  classical
  dsimp only
  let continuation : RawTrajectory d N :=
    historyFreeContinuation (restrictTrajectory certificate.trajectory a)
  have continuationAdmissible : AdmissibleTrajectory epsilon continuation :=
    admissibleTrajectory_historyFreeContinuation certificate.admissible a
  have originalPrefix : TrajectoryPrefixEquivalent a certificate.trajectory
      continuation :=
    (restrictTrajectory_historyFreeContinuation
      (restrictTrajectory certificate.trajectory a)).symm
  constructor
  · intro agrees time timeIn pair precollisional
    apply Bool.eq_false_of_not_eq_true
    intro enabled
    have history : TrajectoryPrefixEquivalent time certificate.trajectory
        continuation := by
      apply trajectoryPrefixEquivalent_iff.mpr
      intro earlier earlierBefore
      exact (trajectoryPrefixEquivalent_iff.mp agrees) earlier
        (earlierBefore.trans timeIn.2.le)
    have sourceEnabled : ModifiedCollisionEnabledAt Pro certificate.trajectory
        certificate.admissible time pair :=
      (modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
        certificate.admissible continuationAdmissible history pair).mpr
          ⟨precollisional, enabled⟩
    obtain ⟨first, second, normal, _, collision⟩ :=
      (certificate.collision_iff_enabled time pair).mpr sourceEnabled
    have continuedCollision : Boltzmann.HardSphere.CollisionAt epsilon
        continuation time :=
      ⟨first, second, normal,
        (agrees.collisionAtPair_iff_of_lt timeIn.2 epsilon first second normal).mp
          collision⟩
    have beforeStart :=
      ((collisionAt_historyFreeContinuation_iff certificate.admissible a time).mp
        continuedCollision).1
    exact (not_lt_of_ge timeIn.1) beforeStart
  · intro rejected
    have noEvent : ∀ time : ℝ≥0, time ∈ Ico a b →
        ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time := by
      intro time timeIn collision
      let events : Finset ℝ≥0 :=
        regular.collisionTimeFinset.filter (fun query => query ∈ Ico a b)
      have eventSpec (query : ℝ≥0) : query ∈ events ↔
          Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory query ∧
            query ∈ Ico a b := by
        constructor
        · intro member
          obtain ⟨inFinset, inInterval⟩ := Finset.mem_filter.mp member
          exact ⟨(regular.mem_collisionTimeFinset.mp inFinset).1, inInterval⟩
        · rintro ⟨atQuery, inInterval⟩
          exact Finset.mem_filter.mpr
            ⟨regular.mem_collisionTimeFinset.mpr ⟨atQuery, inInterval.2.le⟩,
              inInterval⟩
      have nonempty : events.Nonempty :=
        ⟨time, (eventSpec time).mpr ⟨collision, timeIn⟩⟩
      let first := events.min' nonempty
      have firstSpec : Boltzmann.HardSphere.CollisionAt epsilon
          certificate.trajectory first ∧ first ∈ Ico a b :=
        (eventSpec first).mp (Finset.min'_mem events nonempty)
      have noEarlier (query : ℝ≥0) (inInterval : query ∈ Ico a first) :
          ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory query := by
        intro atQuery
        have member : query ∈ events := (eventSpec query).mpr
          ⟨atQuery, inInterval.1, inInterval.2.trans firstSpec.2.2⟩
        have firstBefore : first ≤ query := Finset.min'_le events query member
        exact (not_le_of_gt inInterval.2) firstBefore
      have history : TrajectoryPrefixEquivalent first certificate.trajectory
          continuation := by
        rcases eq_or_lt_of_le firstSpec.2.1 with equal | afterStart
        · rw [← equal]
          exact originalPrefix
        · have noStart : ¬ Boltzmann.HardSphere.CollisionAt epsilon
              certificate.trajectory a := noEarlier a ⟨le_rfl, afterStart⟩
          have interval : CollisionFreeInterval epsilon certificate.trajectory a first := by
            refine ⟨afterStart, Set.disjoint_left.mpr ?_⟩
            intro query inInterval atQuery
            exact noEarlier query ⟨inInterval.1.le, inInterval.2⟩ atQuery
          exact prefixEquivalent_freeContinuation_of_collisionFree certificate interval noStart
      obtain ⟨left, right, normal, atFirst⟩ := firstSpec.1
      let pair : DistinctParticlePair N :=
        distinctParticlePair left right atFirst.precollisional.1
      have sourceCollision : ParticlePairCollisionAt epsilon certificate.trajectory
          first pair := ⟨left, right, normal, rfl, atFirst⟩
      have continuedEnabled : ModifiedCollisionEnabledAt Pro continuation
          continuationAdmissible first pair :=
        (modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
          certificate.admissible continuationAdmissible history pair).mp
            ((certificate.collision_iff_enabled first pair).mp sourceCollision)
      have disabled := rejected first firstSpec.2 pair continuedEnabled.1
      have enabled := continuedEnabled.2
      rw [disabled] at enabled
      contradiction
    have noStart : ¬ Boltzmann.HardSphere.CollisionAt epsilon
        certificate.trajectory a := noEvent a ⟨le_rfl, before⟩
    have interval : CollisionFreeInterval epsilon certificate.trajectory a b := by
      refine ⟨before, Set.disjoint_left.mpr ?_⟩
      intro time timeIn collision
      exact noEvent time ⟨timeIn.1.le, timeIn.2⟩ collision
    exact prefixEquivalent_freeContinuation_of_collisionFree certificate interval noStart

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
