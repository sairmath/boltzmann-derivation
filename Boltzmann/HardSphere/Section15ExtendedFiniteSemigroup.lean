module

public import Boltzmann.HardSphere.ModifiedAEFixedQueryContactExclusion
public import Boltzmann.HardSphere.ExtendedCertificateRestart
public import Boltzmann.HardSphere.CertifiedFiniteHistoryUniqueness
public import Boltzmann.HardSphere.Section15PhysicalSectorAgreement

/-!
# E semigroup from actual finite histories, with no semigroup input

Source: Proposition 4.5(2) and Appendix A. At each FIXED restart time,
finite-word backward-null preservation excludes physical contact and the
selected exceptional set at the reached state. The literal translated E
certificate has finite collisions by an injection into the original event
set. Proved finite-history uniqueness identifies it with the selected
continuation. One initial AE set works for all continuation times after
this fixed restart; no common AE set for all restart times is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

/-- Every collision of the literal restart injects into the original
closed event set, at its translated physical time. -/
theorem ExtendedDynamicsCertificate.section15_restart_finite
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial) (start query : ℝ≥0)
    (noCollision : ¬ CollisionAt epsilon certificate.trajectory start)
    (finiteHistory : (collisionTimesUpTo epsilon certificate.trajectory (query + start)).Finite) :
    (collisionTimesUpTo epsilon
      (certificate.restart_of_not_collisionAt start noCollision).trajectory query).Finite := by
  have finitePreimage := finiteHistory.preimage
    (show Function.Injective (fun time : ℝ≥0 => time + start) from
      fun _ _ equal => add_right_cancel equal).injOn
  apply finitePreimage.subset
  intro time member
  obtain ⟨first, second, normal, collision⟩ := member.1
  refine ⟨?_, ?_⟩
  · apply (certificate.collisionAt_iff_exists_precollisional (time + start)).mpr
    exact ⟨first, second, normal, collision.precollisional⟩
  · change time + start ≤ query + start
    simpa only [add_comm] using add_le_add_right (show time ≤ query from member.2) start

namespace ModifiedDynamicsAERealization

/-- The actual selected E map is a semigroup AE from finite physical
histories alone. The restart time is fixed outside the initial AE binder. -/
theorem section15_ae_allContinuationTimes_extended_add
    {d N : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (extended : ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d N epsilon))
    (finiteHistory : ∀ initial (outside : initial ∉ extended.exceptional) (query : ℝ≥0),
      (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory query).Finite)
    (start : ℝ≥0) :
    ∀ᵐ initial ∂volume, ∀ time : ℝ≥0,
      extended.flowMap (time + start) initial =
        extended.flowMap time (extended.flowMap start initial) := by
  have reachedGood : ∀ᵐ initial ∂volume,
      extended.flowMap start initial ∉ extended.exceptional :=
    (extended.tendsto_ae_flowMap_of_finiteCollisions
      (M := section15PhysicalSectorCarrier N) hd he start
      (fun initial outside => finiteHistory initial outside start))
      (measure_eq_zero_iff_ae_notMem.mp extended.exceptional_null)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp extended.exceptional_null,
    extended.ae_allTrajectories_noCollisionAt_query_of_finiteCollisions
      (M := section15PhysicalSectorCarrier N) hd he start
      (fun initial outside => finiteHistory initial outside start), reachedGood]
    with initial outside excludes reached
  let certificate : ExtendedDynamicsCertificate epsilon initial := extended.certificate initial outside
  have selected (time : ℝ≥0) : extended.flowMap time initial = certificate.trajectory time :=
    extended.flowMapWithFallback_apply_of_not_mem (fun _ state => state) time initial outside
  have noCollision : ¬ CollisionAt epsilon certificate.trajectory start :=
    excludes certificate.trajectory (selected start).symm
  have restartGood : certificate.trajectory start ∉ extended.exceptional := by
    rwa [← selected start]
  let restarted := certificate.restart_of_not_collisionAt start noCollision
  let continuation := extended.certificate (certificate.trajectory start) restartGood
  intro time
  have history := restarted.prefixEquivalent_of_finiteCollisions continuation rfl time
    (certificate.section15_restart_finite start time noCollision
      (finiteHistory initial outside (time + start)))
    (finiteHistory (certificate.trajectory start) restartGood time)
  have value := (trajectoryPrefixEquivalent_iff.mp history) time le_rfl
  calc
    extended.flowMap (time + start) initial = certificate.trajectory (time + start) := selected _
    _ = restarted.trajectory time := rfl
    _ = continuation.trajectory time := value
    _ = extended.flowMap time (certificate.trajectory start) :=
      (extended.flowMapWithFallback_apply_of_not_mem
        (fun _ state => state) time (certificate.trajectory start) restartGood).symm
    _ = extended.flowMap time (extended.flowMap start initial) :=
      congrArg (extended.flowMap time) (selected start).symm

/-- Fixed-pair specialization, still only an initial-AE map identity. -/
theorem section15_ae_extended_add
    {d N : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (extended : ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d N epsilon))
    (finiteHistory : ∀ initial (outside : initial ∉ extended.exceptional) (query : ℝ≥0),
      (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory query).Finite)
    (time start : ℝ≥0) :
    extended.flowMap (time + start) =ᵐ[volume]
      fun initial => extended.flowMap time (extended.flowMap start initial) :=
  (extended.section15_ae_allContinuationTimes_extended_add hd he finiteHistory start).mono
    (fun _ allTimes => allTimes time)

end ModifiedDynamicsAERealization
end
end Boltzmann.HardSphere
