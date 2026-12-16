module

public import Boltzmann.HardSphere.CertifiedFreeContinuationSourceCriterion

/-!
# A genuine first-event source criterion on the incoming free continuation

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15,
Remark 3.16 and Appendix A, printed pages 27, 29--30 and 186--188.

For an ACTUAL finite-history certificate, rejection of all original
non-strict pre-collisions on [a,event), followed by acceptance of the
tested pair on the same explicit free continuation at event, is
equivalent to actual prefix agreement AND an ACTUAL collision of that
same unordered pair. It is not merely an assumed phase-alignment rule.
The same actual collision iff transports the terminal gate through the
derived closed-prefix equality. No outgoing-germ locality at that
endpoint is falsely inferred from the prefix alone.

The case a = event is retained: the earlier test is empty and the
original incoming prefix is already known. A collision at time zero
is allowed. The path value at the event remains incoming; its actual
collision predicate includes the genuine outgoing update.

A separate reader proves that prefix agreement excludes every earlier
actual collision in [a,event). This is a first-event source converse,
not a constructed global trajectory or a full finite-word partition.
No oracle identification, strict replacement of grazing pre-collisions,
measurability or existence of a certified initial state is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Set
open scoped NNReal

noncomputable section

/-- Agreement with the explicit incoming free continuation rules out
all ACTUAL collisions before the query, including the lower endpoint. -/
theorem noCollision_before_of_prefixEquivalent_historyFreeContinuation
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial) {a event : ℝ≥0}
    (agrees : TrajectoryPrefixEquivalent event certificate.trajectory
      (historyFreeContinuation (restrictTrajectory certificate.trajectory a))) :
    ∀ time : ℝ≥0, time ∈ Ico a event →
      ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time := by
  intro time timeIn collision
  obtain ⟨first, second, normal, collision⟩ := collision
  have continued : Boltzmann.HardSphere.CollisionAt epsilon
      (historyFreeContinuation (restrictTrajectory certificate.trajectory a)) time :=
    ⟨first, second, normal,
      (agrees.collisionAtPair_iff_of_lt timeIn.2 epsilon first second normal).mp collision⟩
  have earlier := ((collisionAt_historyFreeContinuation_iff
    certificate.admissible a time).mp continued).1
  exact (not_lt_of_ge timeIn.1) earlier

/-- The first genuine pair collision is determined by the SAME rule on
the explicit free continuation: reject every earlier non-strict contact,
then enable this actual pair at the terminal incoming state. -/
theorem prefixEquivalent_and_pairCollision_iff_freeContinuationFirstEvent
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {a event : ℝ≥0} (before : a ≤ event)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory event)
    (pair : DistinctParticlePair N) :
    let continuation := historyFreeContinuation (restrictTrajectory certificate.trajectory a)
    let admissible := admissibleTrajectory_historyFreeContinuation certificate.admissible a
    (TrajectoryPrefixEquivalent event certificate.trajectory continuation ∧
      ParticlePairCollisionAt epsilon certificate.trajectory event pair) ↔
      (∀ time : ℝ≥0, time ∈ Ico a event →
        ∀ earlierPair : DistinctParticlePair N,
          ParticlePairPrecollisionalAt epsilon continuation time earlierPair →
            Pro time (admissibleHistoryOfTrajectory continuation admissible time)
              earlierPair = false) ∧
      ParticlePairPrecollisionalAt epsilon continuation event pair ∧
        Pro event (admissibleHistoryOfTrajectory continuation admissible event) pair = true := by
  dsimp only
  let continuation := historyFreeContinuation (restrictTrajectory certificate.trajectory a)
  have admissible : AdmissibleTrajectory epsilon continuation :=
    admissibleTrajectory_historyFreeContinuation certificate.admissible a
  have prefixIff : TrajectoryPrefixEquivalent event certificate.trajectory continuation ↔
      ∀ time : ℝ≥0, time ∈ Ico a event →
        ∀ earlierPair : DistinctParticlePair N,
          ParticlePairPrecollisionalAt epsilon continuation time earlierPair →
            Pro time (admissibleHistoryOfTrajectory continuation admissible time)
              earlierPair = false := by
    rcases lt_or_eq_of_le before with strict | equal
    · exact certificate.prefixEquivalent_historyFreeContinuation_iff_rejectsPrecollisions
        strict regular
    · subst event
      constructor
      · intro _agrees time timeIn _earlierPair _precollisional
        exact ((lt_irrefl a) (timeIn.1.trans_lt timeIn.2)).elim
      · intro _rejected
        exact (restrictTrajectory_historyFreeContinuation
          (restrictTrajectory certificate.trajectory a)).symm
  constructor
  · rintro ⟨agrees, collision⟩
    have enabled := (modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
      certificate.admissible admissible agrees pair).mp
        ((certificate.collision_iff_enabled event pair).mp collision)
    exact ⟨prefixIff.mp agrees, enabled.1, enabled.2⟩
  · rintro ⟨rejected, precollisional, enabled⟩
    have agrees := prefixIff.mpr rejected
    refine ⟨agrees, (certificate.collision_iff_enabled event pair).mpr ?_⟩
    exact (modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
      certificate.admissible admissible agrees pair).mpr ⟨precollisional, enabled⟩

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
