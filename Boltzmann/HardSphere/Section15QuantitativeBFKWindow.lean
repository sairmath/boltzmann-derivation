module

public import Boltzmann.HardSphere.BFKSubsystemWindow
public import Boltzmann.HardSphere.Section15SubsystemCollisionBound
public import Boltzmann.HardSphere.AlexanderExtendedLocalFiniteness

/-!
# Construction of the Section 15 subsystem/subinterval BFK input

Locked source: arXiv:2408.07818v3, proof of Proposition 15.2 with
footnote 17 (printed page 179), and Appendix A, proof of Proposition
4.5(6) (printed pages 187--188).

`SubintervalSubsystemBFKInput` is a premise of the Proposition 15.2 count
`actual_history_card_le_moleculeCollisionBound`, hence of the Section 15
partition consumed by Proposition 15.1, Proposition 6.3 and Theorem 1.
It is CONSTRUCTED below for every actual E-dynamics certificate, literal
injective particle restriction and order-connected time window, bounded or
not, on which the retained particles do not collide with omitted ones.

The only collision-count input is the proved finite-path BFK theorem
`BFK.PhysicalFiniteTrajectory.collisionCount_le_bFKCollisionBound`, applied
through the ported subsystem kernel `subsystemCollisionCount_le_bFKCollisionBound`
to the ACTUAL retained particle number. That theorem permits optional
reflections, which is exactly the subcollection-table situation of
Appendix A. The certificate supplies admissibility and positive diameter;
`ModifiedDynamicsCertificate.freeFlightTrajectory` supplies the exact
particle-local free flight; and
`ExtendedDynamicsCertificate.satisfiesBFKCollisionBound` supplies finiteness
of the whole ambient collision set, which covers unbounded windows. None
of these is an assumption of this module, and no restricted dynamics
certificate, count bound or AE statement is used.

The constructed bound is the ordinary constant `bFKCollisionBound K` of the
retained particle count `K`. The printed Appendix A constant
`extendedCollisionBound K = choose(K,2) * bFKCollisionBound K` follows for
`K ≥ 2`; for `K ≤ 1` the restricted collision set is empty.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.Section15

open Set
open scoped NNReal

variable {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}

/-- The literal restriction along an injective label map and the canonical
restriction to its image set have the SAME internal collision times in any
time set. Both directions keep the original time and physical labels; the
reverse direction uses the ambient collision law, not a count identity. -/
theorem collisionTimes_subsystemTrajectory_inter_eq
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (window : Set ℝ≥0) :
    collisionTimes epsilon (subsystemTrajectory gamma embedding) ∩ window =
      subsystemCollisionTimes epsilon gamma (Finset.univ.map embedding) window := by
  ext time
  constructor
  · rintro ⟨⟨first, second, normal, localCollision⟩, inWindow⟩
    obtain ⟨ambientNormal, ambientCollision⟩ :=
      (subsystem_exists_collisionAtPair_iff admissible embedding time first second).mp
        ⟨normal, localCollision⟩
    obtain ⟨localFirst, firstEq⟩ :=
      (mem_iff_exists_subsystemLabel (Finset.univ.map embedding) (embedding first)).mp
        (Finset.mem_map_of_mem embedding (Finset.mem_univ first))
    obtain ⟨localSecond, secondEq⟩ :=
      (mem_iff_exists_subsystemLabel (Finset.univ.map embedding) (embedding second)).mp
        (Finset.mem_map_of_mem embedding (Finset.mem_univ second))
    refine ⟨inWindow, localFirst, localSecond, ambientNormal, ?_⟩
    rw [firstEq, secondEq]
    exact ambientCollision
  · rintro ⟨inWindow, first, second, normal, collision⟩
    obtain ⟨localFirst, -, firstEq⟩ :=
      Finset.mem_map.mp (subsystemLabel_mem (Finset.univ.map embedding) first)
    obtain ⟨localSecond, -, secondEq⟩ :=
      Finset.mem_map.mp (subsystemLabel_mem (Finset.univ.map embedding) second)
    refine ⟨⟨localFirst, localSecond, normal, ?_⟩, inWindow⟩
    apply collisionAtPair_restrict_subsystem embedding
    rw [firstEq, secondEq]
    exact collision

/-- Section 15's one-sided isolation along an injective label map is the
two-sided no-cross-boundary law for its image set, on the same time set. -/
theorem IsolatedSubsystemOn.noCrossBoundaryCollisions
    {embedding : Fin K ↪ Fin N} {window : Set ℝ≥0}
    (isolated : IsolatedSubsystemOn epsilon gamma embedding window) :
    NoCrossBoundaryCollisions epsilon gamma (Finset.univ.map embedding) window := by
  have member (particle : Fin N) :
      particle ∈ Finset.univ.map embedding ↔ particle ∈ Set.range embedding := by
    simp
  intro time inWindow first second normal collision
  rw [member, member]
  constructor
  · rintro ⟨localFirst, rfl⟩
    exact isolated time inWindow localFirst second normal collision
  · rintro ⟨localSecond, rfl⟩
    exact isolated time inWindow localSecond first (-normal) collision.swap

/-- The pointwise subsystem BFK bound for an actual E-certificate, with the
ordinary constant of the ACTUAL retained particle count `K`. The window is
any order-connected time set, bounded or not, on which the retained
particles do not collide with omitted particles. -/
theorem extendedCertificate_isolatedSubsystem_bFK
    {initial : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (embedding : Fin K ↪ Fin N) (window : Set ℝ≥0)
    (connected : window.OrdConnected)
    (isolated : IsolatedSubsystemOn epsilon certificate.trajectory embedding window) :
    (collisionTimes epsilon (subsystemTrajectory certificate.trajectory embedding) ∩
        window).Finite ∧
      ((collisionTimes epsilon (subsystemTrajectory certificate.trajectory embedding) ∩
        window).ncard : ℝ) ≤ bFKCollisionBound K := by
  have carrier := collisionTimes_subsystemTrajectory_inter_eq certificate.admissible
    embedding window
  have finite : (subsystemCollisionTimes epsilon certificate.trajectory
      (Finset.univ.map embedding) window).Finite := by
    rw [← carrier]
    apply certificate.satisfiesBFKCollisionBound.collisionTimesFinite.subset
    rintro time ⟨⟨first, second, normal, localCollision⟩, -⟩
    obtain ⟨ambientNormal, ambientCollision⟩ :=
      (subsystem_exists_collisionAtPair_iff certificate.admissible embedding time
        first second).mp ⟨normal, localCollision⟩
    exact ⟨_, _, ambientNormal, ambientCollision⟩
  have bound := subsystemCollisionCount_le_bFKCollisionBound
    certificate.diameter_positive certificate.admissible certificate.freeFlightTrajectory
    (Finset.univ.map embedding) window connected isolated.noCrossBoundaryCollisions finite
  have count : (Finset.univ.map embedding).card = K := by simp
  rw [count] at bound
  rw [carrier]
  exact ⟨finite, bound⟩

/-- The explicit Section 15 subsystem/subinterval BFK input is CONSTRUCTED.
The printed Appendix A constant follows from the ordinary one for at least
two retained particles; with at most one retained particle the restricted
path has no collision at all. -/
theorem subintervalSubsystemBFKInput : SubintervalSubsystemBFKInput where
  isolated_collision_bound := by
    intro d N K epsilon initial certificate embedding window _dimension _positive
      connected isolated
    obtain ⟨finite, bound⟩ :=
      extendedCertificate_isolatedSubsystem_bFK certificate embedding window connected isolated
    refine ⟨finite, ?_⟩
    by_cases pairs : 2 ≤ K
    · exact bound.trans (bFKCollisionBound_le_extendedCollisionBound pairs)
    · rw [collisionTimes_eq_empty_of_particles_le_one _ (by omega), Set.empty_inter,
        Set.ncard_empty, Nat.cast_zero]
      exact extendedCollisionBound_nonneg K

end Boltzmann.HardSphere.Section15

end
