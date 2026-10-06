module

public import Boltzmann.HardSphere.Section4CausalSubsystemGate
public import Boltzmann.HardSphere.Section4ActualTruncationGateAgreement
public import Boltzmann.HardSphere.Section5CausalReplayGoverningNaturality
public import Boltzmann.HardSphere.CertifiedFiniteLocalCandidateUniqueness

/-!
# Reading an accepted physical pair in its actual truncated subsystem

The full path can have any governing property. Its isolated particle block
has the same original closed history as a genuine T certificate. The proved
subsystem guard theorem reads the ambient finite gate in that block, where
the actual certificate produces the collision. Equality on a longer closed
prefix supplies both outgoing germs when lifting the collision back.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The two actual local velocity jumps identify the same physical pair
in the admissible ambient trajectory. This needs no subsystem dynamics
assumption and is shared by the actual Chapter 5 consumers. -/
theorem lift_restricted_collision
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (embedding : Fin K ↪ Fin N)
    {time : ℝ≥0} {first second : Fin K} {normal : Velocity d}
    (collision : CollisionAtPair epsilon (fun t i => gamma t (embedding i))
      time first second normal) :
    ∃ normal : Velocity d, CollisionAtPair epsilon gamma time
      (embedding first) (embedding second) normal := by
  have firstJump : VelocityDiscontinuousAt gamma (embedding first) time := collision.discontinuities.first
  have secondJump : VelocityDiscontinuousAt gamma (embedding second) time := collision.discontinuities.second
  obtain ⟨i, j, ambientNormal, ambientCollision⟩ := admissible.collisionLaw ⟨embedding first, firstJump⟩
  rcases (ambientCollision.discontinuities.only (embedding first)).mp firstJump with fi | fj <;>
    rcases (ambientCollision.discontinuities.only (embedding second)).mp secondJump with si | sj
  · exact (collision.discontinuities.distinct (embedding.injective (fi.trans si.symm))).elim
  · exact ⟨ambientNormal, by simpa only [fi, sj] using ambientCollision⟩
  · exact ⟨-ambientNormal, by simpa only [fj, si] using ambientCollision.swap⟩
  · exact (collision.discontinuities.distinct (embedding.injective (fj.trans sj.symm))).elim

/-- An ambient finite-history gate and precollision inside an isolated
actual T block force a real collision of the SAME ambient trajectory.
The source is not assumed to be T. The longer coordinate agreement is the
actual block readback needed for its outgoing collision germs. -/
theorem collision_of_actualSubsystem_finiteGate
    {d N K : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N} (source : ModifiedDynamicsCertificate epsilon Pro initial)
    {Lambda Gamma : ℕ} {localInitial : Configuration d K}
    (localSource : ModifiedDynamicsCertificate epsilon
      (alexanderTruncatedHistoryGoverningProperty Lambda Gamma) localInitial)
    (embedding : Fin K ↪ Fin N) {horizon query : ℝ≥0}
    (before : query < horizon)
    (same : ∀ time ≤ horizon, ∀ particle,
      source.trajectory time (embedding particle) = localSource.trajectory time particle)
    (sourceRegular : RegularTrajectoryOn epsilon source.trajectory query)
    (localRegular : RegularTrajectoryOn epsilon localSource.trajectory query)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (particle : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time (embedding particle) other normal →
          other ∈ Set.range embedding)
    (first second : Fin K) (different : first ≠ second)
    (gate : sourceRegular.section4FiniteHistoryPairGate .particleLineCount Lambda Gamma
      (distinctParticlePair (embedding first) (embedding second) (embedding.injective.ne different)))
    (precollision : ParticlePairPrecollisionalAt epsilon source.trajectory query
      (distinctParticlePair (embedding first) (embedding second) (embedding.injective.ne different))) :
    ParticlePairCollisionAt epsilon source.trajectory query
      (distinctParticlePair (embedding first) (embedding second) (embedding.injective.ne different)) := by
  obtain ⟨continuationRegular, gateEq⟩ := section4CausalHistoryGoverning_subsystem_of_isolated
    source embedding query sourceRegular.collisionTimesFinite isolated .particleLineCount Lambda Gamma
  have fullGate : section4CausalHistoryGoverning .particleLineCount Lambda Gamma query
      (source.history query) (distinctParticlePair (embedding first) (embedding second)
        (embedding.injective.ne different)) = true :=
    (section4CausalHistoryGoverning_actual_iff sourceRegular .particleLineCount Lambda Gamma _).mpr gate
  have blockGate := (gateEq first second different).trans fullGate
  have history : admissibleHistoryOfTrajectory
      (fun time particle => historyFreeContinuation (restrictTrajectory source.trajectory query)
        time (embedding particle)) continuationRegular.admissible query =
      admissibleHistoryOfTrajectory localSource.trajectory localSource.admissible query := by
    apply Subtype.ext
    funext time particle
    change historyFreeContinuation (restrictTrajectory source.trajectory query) time.1
        (embedding particle) = localSource.trajectory time.1 particle
    have read := trajectoryPrefixEquivalent_iff.mp
      (restrictTrajectory_historyFreeContinuation (restrictTrajectory source.trajectory query))
      time.1 time.2.2
    exact (congrFun read (embedding particle)).trans (same time.1 (time.2.2.trans before.le) particle)
  rw [history, section4CausalHistoryGoverning_eq_alexander_of_regular localRegular Lambda Gamma] at blockGate
  obtain ⟨normal, contact⟩ :=
    (particlePairPrecollisionalAt_distinctParticlePair_iff (embedding.injective.ne different)).mp precollision
  have localPre : PrecollisionalAt epsilon localSource.trajectory query first second normal :=
    ⟨different, by
      have read := contact.2
      change PrecollisionalAtNormal epsilon
        (source.trajectory query (embedding first)) (source.trajectory query (embedding second)) normal at read
      simpa only [same query before.le] using read⟩
  have localCollision := (localSource.collision_iff_enabled query
    (distinctParticlePair first second different)).mpr ⟨⟨first, second, normal, rfl, localPre⟩, blockGate⟩
  obtain ⟨normal, localCollision⟩ :=
    (particlePairCollisionAt_distinctParticlePair_iff different).mp localCollision
  have prefixes : TrajectoryPrefixEquivalent horizon
      (fun time particle => source.trajectory time (embedding particle)) localSource.trajectory := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time bounded
    funext particle
    exact same time bounded particle
  have restricted := (prefixes.collisionAtPair_iff_of_lt before epsilon first second normal).mpr localCollision
  obtain ⟨normal, collision⟩ := lift_restricted_collision source.admissible embedding restricted
  exact ⟨embedding first, embedding second, normal, rfl, collision⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
