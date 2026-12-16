module

public import Boltzmann.HardSphere.BareExtendedCertificateRestart
public import Boltzmann.Molecule.StrictPrefixCollisionLocality

/-!
# Exact physical pair transfer from a shifted closed piece history

An actual piece history agrees with the original whole trajectory through
its original particle embedding and literal time shift. Strictly inside
the local interval, the SAME physical unordered pair collides precisely
when its original ambient pair does. Local whole admissibility at that
same shifted time suffices to recover the ambient pair from its two jumps.
No governing rule, future history or particle-complement behavior is
inferred from the mere equality of the retained particle phases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ShiftedPieceCollision
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Actual collisions of every specified pair correspond on the strict
local interior, with the ORIGINAL particle injection and time translation.
Ambient admissibility is used only at the queried physical time. -/
theorem particlePairCollision_iff
    {d N K : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {localGamma : RawTrajectory d K}
    {times : Set ℝ≥0} (admissible : AdmissibleTrajectoryOn epsilon gamma times)
    (embedding : Fin K ↪ Fin N) (start duration : ℝ≥0)
    (same : ∀ time ≤ duration, ∀ particle,
      localGamma time particle = gamma (time + start) (embedding particle))
    (query : ℝ≥0) (positive : 0 < query) (before : query < duration)
    (timeIn : query + start ∈ times)
    (first second : Fin K) (different : first ≠ second) :
    ParticlePairCollisionAt epsilon localGamma query (distinctParticlePair first second different) ↔
      ParticlePairCollisionAt epsilon gamma (query + start)
        (distinctParticlePair (embedding first) (embedding second)
          (fun equal => different (embedding.injective equal))) := by
  let projected : RawTrajectory d K := fun time particle => gamma (time + start) (embedding particle)
  have history : TrajectoryPrefixEquivalent duration localGamma projected := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time bounded
    exact funext (same time bounded)
  rw [particlePairCollisionAt_distinctParticlePair_iff,
    particlePairCollisionAt_distinctParticlePair_iff]
  constructor
  · rintro ⟨normal, collision⟩
    have localCollision := (history.collisionAtPair_iff_of_lt before epsilon first second normal).mp collision
    have firstJump : VelocityDiscontinuousAt gamma (embedding first) (query + start) :=
      (velocityDiscontinuousAt_timeShift_iff_of_pos gamma (embedding first) start query positive).mp
        localCollision.discontinuities.first
    have secondJump : VelocityDiscontinuousAt gamma (embedding second) (query + start) :=
      (velocityDiscontinuousAt_timeShift_iff_of_pos gamma (embedding second) start query positive).mp
        localCollision.discontinuities.second
    obtain ⟨left, right, ambientNormal, ambientCollision⟩ :=
      admissible.collisionLaw timeIn ⟨embedding first, firstJump⟩
    rcases (ambientCollision.discontinuities.only (embedding first)).mp firstJump with fl | fr <;>
      rcases (ambientCollision.discontinuities.only (embedding second)).mp secondJump with sl | sr
    · exact False.elim (different (embedding.injective (fl.trans sl.symm)))
    · subst left
      subst right
      exact ⟨ambientNormal, ambientCollision⟩
    · subst left
      subst right
      exact ⟨-ambientNormal, ambientCollision.swap⟩
    · exact False.elim (different (embedding.injective (fr.trans sr.symm)))
  · rintro ⟨normal, collision⟩
    have shifted := collision.timeShift_of_pos start query positive
    have localCollision : CollisionAtPair epsilon projected query first second normal := by
      refine ⟨?_, ?_, shifted.outgoing⟩
      · exact ⟨different, shifted.precollisional.2⟩
      · refine ⟨different, shifted.discontinuities.first, shifted.discontinuities.second, ?_⟩
        intro particle
        change VelocityDiscontinuousAt (rawTrajectoryTimeShift gamma start) (embedding particle) query ↔ _
        rw [shifted.discontinuities.only]
        exact or_congr embedding.injective.eq_iff embedding.injective.eq_iff
    exact ⟨normal, (history.collisionAtPair_iff_of_lt before epsilon first second normal).mpr localCollision⟩

end
end Boltzmann.HardSphere.Section5ShiftedPieceCollision
