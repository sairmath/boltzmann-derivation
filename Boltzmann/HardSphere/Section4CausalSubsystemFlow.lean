module

public import Boltzmann.HardSphere.Section4CausalSubsystemGate
public import Boltzmann.HardSphere.CertifiedFiniteLocalCandidateUniqueness

/-!
# Original closed prefixes of independently certified causal subsystems

For the same concrete causal reading and thresholds, compare a genuine source
certificate with an independent local certificate at the literal restricted
initial configuration. Each original closed collision history is finite, and
actual source collisions retain every partner of an embedded particle through
the query. The literal incoming continuation supplies a regular candidate.
Shorter-query gate locality proves its actual collision and disabled-flight
laws, and finite local-law uniqueness identifies the original closed prefixes.

This is the finite-certificate comparison in Lemma 5.6 proof part 1. Query zero,
empty subsystems, and original terminal collisions are included. It constructs
no independent certificate, original-rule global cutoff certificate, legacy
Definition53 migration, physical factorization, or complete Lemma 5.6 theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

noncomputable section

private theorem subsystemFlow_collision_restrict
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (embedding : Fin K ↪ Fin N)
    {time : ℝ≥0} {first second : Fin K} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma time
      (embedding first) (embedding second) normal) :
    CollisionAtPair epsilon (fun t i => gamma t (embedding i))
      time first second normal := by
  refine ⟨?_, ?_, collision.outgoing⟩
  · exact ⟨fun equal => collision.precollisional.1 (congrArg embedding equal),
      collision.precollisional.2⟩
  · refine ⟨fun equal => collision.discontinuities.distinct (congrArg embedding equal),
      collision.discontinuities.first, collision.discontinuities.second, ?_⟩
    intro particle
    change VelocityDiscontinuousAt gamma (embedding particle) time ↔ _
    rw [collision.discontinuities.only]
    exact or_congr embedding.injective.eq_iff embedding.injective.eq_iff

private theorem subsystemFlow_collision_reflect
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (time : ℝ≥0) (first second : Fin K)
    (collision : ∃ normal : Velocity d,
      CollisionAtPair epsilon (fun t i => gamma t (embedding i))
        time first second normal) :
    ∃ normal : Velocity d,
      CollisionAtPair epsilon gamma time (embedding first) (embedding second) normal := by
  obtain ⟨normal, localCollision⟩ := collision
  have firstJump : VelocityDiscontinuousAt gamma (embedding first) time :=
    localCollision.discontinuities.first
  have secondJump : VelocityDiscontinuousAt gamma (embedding second) time :=
    localCollision.discontinuities.second
  obtain ⟨i, j, ambientNormal, ambientCollision⟩ :=
    admissible.collisionLaw ⟨embedding first, firstJump⟩
  rcases (ambientCollision.discontinuities.only (embedding first)).mp firstJump
      with fi | fj <;>
    rcases (ambientCollision.discontinuities.only (embedding second)).mp secondJump
      with si | sj
  · exact (localCollision.discontinuities.distinct
      (embedding.injective (fi.trans si.symm))).elim
  · subst i
    subst j
    exact ⟨ambientNormal, ambientCollision⟩
  · subst i
    subst j
    exact ⟨-ambientNormal, ambientCollision.swap⟩
  · exact (localCollision.discontinuities.distinct
      (embedding.injective (fj.trans sj.symm))).elim

private theorem subsystemFlow_cutoff_prefix
    {d N K : ℕ} (gamma : RawTrajectory d N)
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0) :
    TrajectoryPrefixEquivalent query
      (fun time particle =>
        historyFreeContinuation (restrictTrajectory gamma query) time (embedding particle))
      (fun time particle => gamma time (embedding particle)) := by
  apply trajectoryPrefixEquivalent_iff.mpr
  intro time before
  funext particle
  exact congrFun ((trajectoryPrefixEquivalent_iff.mp
    (restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)))
      time before) (embedding particle)

private theorem subsystemFlow_cutoff_pairCollision_iff
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (query time : ℝ≥0) (before : time < query)
    (first second : Fin K) (different : first ≠ second) :
    ParticlePairCollisionAt epsilon
      (fun t i => historyFreeContinuation (restrictTrajectory gamma query) t (embedding i))
      time (distinctParticlePair first second different) ↔
    ParticlePairCollisionAt epsilon gamma time
      (distinctParticlePair (embedding first) (embedding second)
        (embedding.injective.ne different)) := by
  let ambient := historyFreeContinuation (restrictTrajectory gamma query)
  have ambientAdmissible : AdmissibleTrajectory epsilon ambient :=
    admissibleTrajectory_historyFreeContinuation admissible query
  have history : TrajectoryPrefixEquivalent query ambient gamma :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)
  rw [particlePairCollisionAt_distinctParticlePair_iff different,
    particlePairCollisionAt_distinctParticlePair_iff (embedding.injective.ne different)]
  constructor
  · intro collision
    obtain ⟨normal, actual⟩ := subsystemFlow_collision_reflect ambientAdmissible
      embedding time first second collision
    exact ⟨normal, (history.collisionAtPair_iff_of_lt before epsilon
      (embedding first) (embedding second) normal).mp actual⟩
  · rintro ⟨normal, actual⟩
    have continued := (history.collisionAtPair_iff_of_lt before epsilon
      (embedding first) (embedding second) normal).mpr actual
    exact ⟨normal, subsystemFlow_collision_restrict embedding continued⟩

private theorem subsystemFlow_cutoff_enabledPair_iff
    {d N K : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma) initial)
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0)
    (sourceFinite : (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time
          (embedding first) other normal → other ∈ Set.range embedding)
    (candidateRegular : RegularTrajectoryOn epsilon
      (fun time particle => historyFreeContinuation
        (restrictTrajectory source.trajectory query) time (embedding particle)) query)
    (time : ℝ≥0) (before : time < query)
    (first second : Fin K) (different : first ≠ second) :
    ModifiedCollisionEnabledAt (section4CausalHistoryGoverning reading Lambda Gamma)
      (fun t i => historyFreeContinuation
        (restrictTrajectory source.trajectory query) t (embedding i))
      candidateRegular.admissible time (distinctParticlePair first second different) ↔
    ModifiedCollisionEnabledAt (section4CausalHistoryGoverning reading Lambda Gamma)
      source.trajectory source.admissible time
      (distinctParticlePair (embedding first) (embedding second)
        (embedding.injective.ne different)) := by
  let C : RawTrajectory d K := fun t i =>
    historyFreeContinuation (restrictTrajectory source.trajectory query) t (embedding i)
  let S : RawTrajectory d K := fun t i =>
    historyFreeContinuation (restrictTrajectory source.trajectory time) t (embedding i)
  let sourceRegular : RegularTrajectoryOn epsilon source.trajectory query :=
    ⟨source.admissible, sourceFinite⟩
  have shortFinite : (collisionTimesUpTo epsilon source.trajectory time).Finite :=
    (sourceRegular.mono before.le).collisionTimesFinite
  have shortIsolated : ∀ instant ∈ Set.Icc 0 time,
      ∀ (particle : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory instant
          (embedding particle) other normal → other ∈ Set.range embedding := by
    intro instant instantBound particle other normal collision
    exact isolated instant ⟨instantBound.1, instantBound.2.trans before.le⟩
      particle other normal collision
  obtain ⟨shortRegular, shortGate⟩ :=
    section4CausalHistoryGoverning_subsystem_of_isolated source embedding time
      shortFinite shortIsolated reading Lambda Gamma
  have longHistory := subsystemFlow_cutoff_prefix source.trajectory embedding query
  have shortHistory := subsystemFlow_cutoff_prefix source.trajectory embedding time
  have samePrefix : TrajectoryPrefixEquivalent time C S := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro earlier earlierBound
    exact ((trajectoryPrefixEquivalent_iff.mp longHistory) earlier
      (earlierBound.trans before.le)).trans
        ((trajectoryPrefixEquivalent_iff.mp shortHistory) earlier earlierBound).symm
  have sameGuard :
      section4CausalHistoryGoverning reading Lambda Gamma time
        (admissibleHistoryOfTrajectory C candidateRegular.admissible time)
        (distinctParticlePair first second different) =
      section4CausalHistoryGoverning reading Lambda Gamma time
        (source.history time)
        (distinctParticlePair (embedding first) (embedding second)
          (embedding.injective.ne different)) := by
    exact (governingProperty_eq_of_prefixEquivalent
      (section4CausalHistoryGoverning reading Lambda Gamma)
      candidateRegular.admissible shortRegular.admissible samePrefix
      (distinctParticlePair first second different)).trans
        (shortGate first second different)
  have atTime : C time = fun particle => source.trajectory time (embedding particle) :=
    (trajectoryPrefixEquivalent_iff.mp longHistory) time before.le
  have samePrecollision :
      ParticlePairPrecollisionalAt epsilon C time
        (distinctParticlePair first second different) ↔
      ParticlePairPrecollisionalAt epsilon source.trajectory time
        (distinctParticlePair (embedding first) (embedding second)
          (embedding.injective.ne different)) := by
    rw [particlePairPrecollisionalAt_distinctParticlePair_iff different,
      particlePairPrecollisionalAt_distinctParticlePair_iff
        (embedding.injective.ne different)]
    constructor
    · rintro ⟨normal, precollision⟩
      refine ⟨normal, embedding.injective.ne different, ?_⟩
      simpa only [atTime] using precollision.2
    · rintro ⟨normal, precollision⟩
      refine ⟨normal, different, ?_⟩
      simpa only [atTime] using precollision.2
  change (ParticlePairPrecollisionalAt epsilon C time
      (distinctParticlePair first second different) ∧
      section4CausalHistoryGoverning reading Lambda Gamma time
        (admissibleHistoryOfTrajectory C candidateRegular.admissible time)
        (distinctParticlePair first second different) = true) ↔
    (ParticlePairPrecollisionalAt epsilon source.trajectory time
      (distinctParticlePair (embedding first) (embedding second)
        (embedding.injective.ne different)) ∧
      section4CausalHistoryGoverning reading Lambda Gamma time
        (source.history time)
        (distinctParticlePair (embedding first) (embedding second)
          (embedding.injective.ne different)) = true)
  rw [sameGuard]
  exact and_congr samePrecollision Iff.rfl

private theorem subsystemFlow_freeFlight_of_eventuallyEq
    {d N : ℕ} {gamma delta : RawTrajectory d N}
    {time : ℝ≥0} {particle : Fin N}
    (agrees : delta =ᶠ[𝓝 time] gamma)
    (flight : OriginalFreeFlightAt gamma particle time) :
    OriginalFreeFlightAt delta particle time := by
  have atTime : delta time = gamma time := agrees.eq_of_nhds
  have transfer : Tendsto Real.toNNReal (𝓝 (time : ℝ)) (𝓝 time) := by
    simpa only [Real.toNNReal_coe] using
      (continuous_real_toNNReal.continuousAt : ContinuousAt Real.toNNReal (time : ℝ)).tendsto
  have germ : originalParticleRealTimePath delta particle =ᶠ[𝓝[Ici 0] (time : ℝ)]
      originalParticleRealTimePath gamma particle :=
    ((transfer.eventually agrees).filter_mono nhdsWithin_le_nhds).mono
      (fun _ equal => congrFun equal particle)
  change HasDerivWithinAt (originalParticleRealTimePath delta particle)
    (Boltzmann.velocity (delta time particle), 0) (Ici 0) (time : ℝ)
  rw [atTime]
  exact flight.congr_of_eventuallyEq_of_mem germ time.2

private theorem subsystemFlow_cutoff_disabledFlight
    {d N K : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma) initial)
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0)
    (sourceFinite : (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time
          (embedding first) other normal → other ∈ Set.range embedding)
    (candidateRegular : RegularTrajectoryOn epsilon
      (fun time particle => historyFreeContinuation
        (restrictTrajectory source.trajectory query) time (embedding particle)) query)
    (particle : Fin K) (time : ℝ≥0) (before : time < query)
    (notEnabled : ¬ ModifiedParticleEnabledAt
      (section4CausalHistoryGoverning reading Lambda Gamma)
      (fun t i => historyFreeContinuation
        (restrictTrajectory source.trajectory query) t (embedding i))
      candidateRegular.admissible particle time) :
    OriginalFreeFlightAt
      (fun t i => historyFreeContinuation
        (restrictTrajectory source.trajectory query) t (embedding i)) particle time := by
  have ambientDisabled : ¬ ModifiedParticleEnabledAt
      (section4CausalHistoryGoverning reading Lambda Gamma)
      source.trajectory source.admissible (embedding particle) time := by
    rintro ⟨partner, different, enabled⟩
    have actual := (source.collision_iff_enabled time
      (distinctParticlePair (embedding particle) partner different)).mpr enabled
    obtain ⟨normal, collision⟩ :=
      (particlePairCollisionAt_distinctParticlePair_iff different).mp actual
    obtain ⟨other, rfl⟩ := isolated time ⟨bot_le, before.le⟩ particle partner normal collision
    have localDifferent : particle ≠ other :=
      fun equal => different (congrArg embedding equal)
    apply notEnabled
    refine ⟨other, localDifferent, ?_⟩
    exact (subsystemFlow_cutoff_enabledPair_iff reading Lambda Gamma source embedding
      query sourceFinite isolated candidateRegular time before particle other
      localDifferent).mpr enabled
  have restrictedFlight : OriginalFreeFlightAt
      (fun t i => source.trajectory t (embedding i)) particle time :=
    source.freeFlight (embedding particle) time ambientDisabled
  have history := subsystemFlow_cutoff_prefix source.trajectory embedding query
  have agrees :
      (fun t i => historyFreeContinuation
        (restrictTrajectory source.trajectory query) t (embedding i)) =ᶠ[𝓝 time]
      (fun t i => source.trajectory t (embedding i)) := by
    filter_upwards [Iio_mem_nhds before] with earlier earlierBound
    exact (trajectoryPrefixEquivalent_iff.mp history) earlier earlierBound.le
  exact subsystemFlow_freeFlight_of_eventuallyEq agrees restrictedFlight

section PublicResult

theorem section4Causal_subsystem_prefixEquivalent
    {d N K : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma) initial)
    (embedding : Fin K ↪ Fin N)
    (localCertificate : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma)
      (fun particle => initial (embedding particle)))
    (query : ℝ≥0)
    (sourceFinite :
      (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (localFinite :
      (collisionTimesUpTo epsilon localCertificate.trajectory query).Finite)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time
          (embedding first) other normal →
            other ∈ Set.range embedding) :
    TrajectoryPrefixEquivalent query localCertificate.trajectory
      (fun time particle => source.trajectory time (embedding particle)) := by
  let C : RawTrajectory d K := fun time particle =>
    historyFreeContinuation (restrictTrajectory source.trajectory query)
      time (embedding particle)
  obtain ⟨candidateRegular, _candidateGate⟩ :=
    section4CausalHistoryGoverning_subsystem_of_isolated source embedding query
      sourceFinite isolated reading Lambda Gamma
  let localRegular : RegularTrajectoryOn epsilon localCertificate.trajectory query :=
    ⟨localCertificate.admissible, localFinite⟩
  have history : TrajectoryPrefixEquivalent query C
      (fun time particle => source.trajectory time (embedding particle)) :=
    subsystemFlow_cutoff_prefix source.trajectory embedding query
  have initialEq : C 0 = fun particle => initial (embedding particle) := by
    have atZero := (trajectoryPrefixEquivalent_iff.mp history) 0 bot_le
    exact atZero.trans (by funext particle; exact congrFun source.initial (embedding particle))
  have candidateCollisionIff : ∀ time : ℝ≥0, time < query →
      ∀ pair : DistinctParticlePair K,
        ParticlePairCollisionAt epsilon C time pair ↔
        ModifiedCollisionEnabledAt (section4CausalHistoryGoverning reading Lambda Gamma)
          C candidateRegular.admissible time pair := by
    intro time before pair
    rcases pair with ⟨pair, pairDifferent⟩
    revert pairDifferent
    refine Sym2.inductionOn pair ?_
    intro first second pairDifferent
    have different : first ≠ second := by simpa using pairDifferent
    change ParticlePairCollisionAt epsilon C time
        (distinctParticlePair first second different) ↔
      ModifiedCollisionEnabledAt (section4CausalHistoryGoverning reading Lambda Gamma)
        C candidateRegular.admissible time (distinctParticlePair first second different)
    exact (subsystemFlow_cutoff_pairCollision_iff source.admissible embedding query
      time before first second different).trans
        ((source.collision_iff_enabled time
          (distinctParticlePair (embedding first) (embedding second)
            (embedding.injective.ne different))).trans
          (subsystemFlow_cutoff_enabledPair_iff reading Lambda Gamma source embedding
            query sourceFinite isolated candidateRegular time before first second different).symm)
  have candidateDisabledFlight : ∀ (particle : Fin K) (time : ℝ≥0), time < query →
      ¬ ModifiedParticleEnabledAt (section4CausalHistoryGoverning reading Lambda Gamma)
        C candidateRegular.admissible particle time → OriginalFreeFlightAt C particle time := by
    intro particle time before notEnabled
    exact subsystemFlow_cutoff_disabledFlight reading Lambda Gamma source embedding query
      sourceFinite isolated candidateRegular particle time before notEnabled
  have comparison := localCertificate.prefixEquivalent_of_localGoverningLaws
    localRegular candidateRegular initialEq candidateCollisionIff candidateDisabledFlight
  exact comparison.trans history

end PublicResult

end

end Boltzmann.HardSphere
