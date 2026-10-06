module

public import Boltzmann.HardSphere.ExtendedDynamics
public import Boltzmann.Molecule.AssociatedReductionIsoTransport
public import Boltzmann.Statistical.ConfigurationAppend

/-!
# Physical relabeling of genuine E-dynamics certificates

The existing configuration action is precomposition: `relabelConfiguration
sigma z i = z (sigma i)`. Consequently an old physical particle `i` has new
label `sigma.symm i`, and an old unordered collision pair is mapped by
`mapDistinctLabelPair sigma.symm`. Event times and oriented collision normals
are unchanged.

The construction below transports actual admissibility, collision laws and
the pointwise free-flight equation, including time zero. Its only governing
property is the constant-true E gate. It asserts no covariance for arbitrary
history-dependent governing properties and uses no dynamics existence input.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal

noncomputable section

/-- The physical configuration relabeling applied at every trajectory time. -/
def physicalRelabelTrajectory {d N : ℕ} (sigma : Equiv.Perm (Fin N))
    (gamma : RawTrajectory d N) : RawTrajectory d N :=
  fun time => relabelConfiguration sigma (gamma time)

/-- A new particle label reads the old particle with label `sigma i`. -/
@[simp]
theorem physicalRelabelTrajectory_apply {d N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (gamma : RawTrajectory d N)
    (time : ℝ≥0) (particle : Fin N) :
    physicalRelabelTrajectory sigma gamma time particle =
      gamma time (sigma particle) := rfl

/-- Old physical labels correspond to new labels under `sigma.symm`. -/
theorem trajectoryConjugate_physicalRelabel {d N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (gamma : RawTrajectory d N) :
    TrajectoryConjugate gamma (physicalRelabelTrajectory sigma gamma) sigma.symm := by
  intro time particle
  simp only [physicalRelabelTrajectory_apply, Equiv.apply_symm_apply]

/-- Physical relabeling preserves the ordered pre-collision law and normal. -/
theorem precollisionalAt_physicalRelabel_iff {d N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (epsilon : ℝ) (gamma : RawTrajectory d N)
    (time : ℝ≥0) (first second : Fin N) (normal : Boltzmann.Velocity d) :
    PrecollisionalAt epsilon (physicalRelabelTrajectory sigma gamma) time
        (sigma.symm first) (sigma.symm second) normal ↔
      PrecollisionalAt epsilon gamma time first second normal :=
  ((trajectoryConjugate_physicalRelabel sigma gamma).precollisionalAt_iff
    epsilon time first second normal).symm

/-- The complete ordered collision law, including the outgoing right limit,
is transported with the inverse physical-label permutation. -/
theorem collisionAtPair_physicalRelabel_iff {d N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (epsilon : ℝ) (gamma : RawTrajectory d N)
    (time : ℝ≥0) (first second : Fin N) (normal : Boltzmann.Velocity d) :
    CollisionAtPair epsilon (physicalRelabelTrajectory sigma gamma) time
        (sigma.symm first) (sigma.symm second) normal ↔
      CollisionAtPair epsilon gamma time first second normal :=
  ((trajectoryConjugate_physicalRelabel sigma gamma).collisionAtPair_iff
    epsilon time first second normal).symm

/-- Relabeling preserves exactly the actual collision times. -/
theorem collisionAt_physicalRelabel_iff {d N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (epsilon : ℝ) (gamma : RawTrajectory d N)
    (time : ℝ≥0) :
    CollisionAt epsilon (physicalRelabelTrajectory sigma gamma) time ↔
      CollisionAt epsilon gamma time :=
  ((trajectoryConjugate_physicalRelabel sigma gamma).collisionAt_iff
    epsilon time).symm

/-- The original unordered physical pair is carried by `sigma.symm`. -/
theorem particlePairPrecollisionalAt_physicalRelabel_iff {d N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (epsilon : ℝ) (gamma : RawTrajectory d N)
    (time : ℝ≥0) (pair : DistinctParticlePair N) :
    ParticlePairPrecollisionalAt epsilon (physicalRelabelTrajectory sigma gamma) time
        (mapDistinctLabelPair sigma.symm pair) ↔
      ParticlePairPrecollisionalAt epsilon gamma time pair :=
  ((trajectoryConjugate_physicalRelabel sigma gamma).particlePairPrecollisionalAt_iff
    epsilon time pair).symm

/-- Actual unordered collision pairs, rather than auxiliary history labels,
are transported by the inverse permutation. -/
theorem particlePairCollisionAt_physicalRelabel_iff {d N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (epsilon : ℝ) (gamma : RawTrajectory d N)
    (time : ℝ≥0) (pair : DistinctParticlePair N) :
    ParticlePairCollisionAt epsilon (physicalRelabelTrajectory sigma gamma) time
        (mapDistinctLabelPair sigma.symm pair) ↔
      ParticlePairCollisionAt epsilon gamma time pair := by
  constructor
  · rintro ⟨i, j, normal, hpair, collision⟩
    refine ⟨sigma i, sigma j, normal, ?_, ?_⟩
    · have hpull := congrArg (Sym2.map (sigma : Fin N → Fin N)) hpair
      simpa only [mapDistinctLabelPair, Sym2.map_map, Equiv.self_comp_symm,
        Sym2.map_id, Sym2.map_id', id_eq, Sym2.map_mk] using hpull
    · exact (collisionAtPair_physicalRelabel_iff sigma epsilon gamma time
        (sigma i) (sigma j) normal).mp (by simpa only [Equiv.symm_apply_apply]
          using collision)
  · rintro ⟨i, j, normal, hpair, collision⟩
    refine ⟨sigma.symm i, sigma.symm j, normal, ?_, ?_⟩
    · change Sym2.map sigma.symm pair.1 = _
      rw [hpair, Sym2.map_mk]
    · exact (collisionAtPair_physicalRelabel_iff sigma epsilon gamma time
        i j normal).mpr collision

/-- Full-axis admissibility is preserved by the physical permutation. -/
theorem AdmissibleTrajectory.physicalRelabel {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} (admissible : AdmissibleTrajectory epsilon gamma)
    (sigma : Equiv.Perm (Fin N)) :
    AdmissibleTrajectory epsilon (physicalRelabelTrajectory sigma gamma) :=
  (trajectoryConjugate_physicalRelabel sigma gamma).admissibleTrajectory_map admissible

/-- The literal within-derivative equation is unchanged under relabeling,
including its real-time extension at zero. -/
theorem modifiedFreeFlightAt_physicalRelabel_iff {d N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (gamma : RawTrajectory d N)
    (particle : Fin N) (time : ℝ≥0) :
    ModifiedFreeFlightAt (physicalRelabelTrajectory sigma gamma) particle time ↔
      ModifiedFreeFlightAt gamma (sigma particle) time := Iff.rfl

/-- A genuine E certificate obtained by physical relabeling. Admissibility,
the exact E collision gate, and pointwise free flight are all proved. -/
def ExtendedDynamicsCertificate.physicalRelabel {d N : ℕ} {epsilon : ℝ}
    {initial : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sigma : Equiv.Perm (Fin N)) :
    ExtendedDynamicsCertificate epsilon (relabelConfiguration sigma initial) where
  dimension_at_least_two := certificate.dimension_at_least_two
  diameter_positive := certificate.diameter_positive
  trajectory := physicalRelabelTrajectory sigma certificate.trajectory
  admissible := certificate.admissible.physicalRelabel sigma
  initial := congrArg (relabelConfiguration sigma) certificate.initial
  collision_iff_enabled := by
    intro time pair
    obtain ⟨oldPair, rfl⟩ := (distinctLabelPairEquiv sigma.symm).surjective pair
    change ParticlePairCollisionAt epsilon _ time (mapDistinctLabelPair sigma.symm oldPair) ↔ _
    simp only [ModifiedCollisionEnabledAt, extendedGoverningProperty_apply, and_true]
    change ParticlePairCollisionAt epsilon _ time (mapDistinctLabelPair sigma.symm oldPair) ↔
      ParticlePairPrecollisionalAt epsilon _ time (mapDistinctLabelPair sigma.symm oldPair)
    rw [particlePairCollisionAt_physicalRelabel_iff,
      particlePairPrecollisionalAt_physicalRelabel_iff]
    exact certificate.pairCollision_iff_precollisional time oldPair
  freeFlight := by
    intro particle time hfree
    apply (modifiedFreeFlightAt_physicalRelabel_iff sigma certificate.trajectory
      particle time).mpr
    apply certificate.freeFlight_of_no_precollisionalPartner (sigma particle) time
    rintro ⟨partner, hne, hpre⟩
    obtain ⟨normal, hpre⟩ :=
      (particlePairPrecollisionalAt_distinctParticlePair_iff hne).mp hpre
    have hneNew : particle ≠ sigma.symm partner := by
      intro heq
      exact hne (by simpa only [Equiv.apply_symm_apply] using congrArg sigma heq)
    apply hfree
    refine ⟨sigma.symm partner, hneNew, ?_⟩
    simp only [ModifiedCollisionEnabledAt, extendedGoverningProperty_apply, and_true]
    apply (particlePairPrecollisionalAt_distinctParticlePair_iff hneNew).mpr
    refine ⟨normal, ?_⟩
    have transported := (precollisionalAt_physicalRelabel_iff sigma epsilon
      certificate.trajectory time (sigma particle) partner normal).mpr hpre
    simpa only [Equiv.symm_apply_apply] using transported

/-- The constructed certificate has exactly the relabeled source trajectory. -/
@[simp]
theorem ExtendedDynamicsCertificate.physicalRelabel_trajectory {d N : ℕ} {epsilon : ℝ}
    {initial : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sigma : Equiv.Perm (Fin N)) :
    (certificate.physicalRelabel sigma).trajectory =
      fun time => relabelConfiguration sigma (certificate.trajectory time) := rfl

/-- Every actual source collision has the same time and inverse-relabeled
unordered physical pair in the constructed certificate, and conversely. -/
theorem ExtendedDynamicsCertificate.physicalRelabel_pairCollision_iff
    {d N : ℕ} {epsilon : ℝ} {initial : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sigma : Equiv.Perm (Fin N)) (time : ℝ≥0) (pair : DistinctParticlePair N) :
    ParticlePairCollisionAt epsilon (certificate.physicalRelabel sigma).trajectory time
        (mapDistinctLabelPair sigma.symm pair) ↔
      ParticlePairCollisionAt epsilon certificate.trajectory time pair :=
  particlePairCollisionAt_physicalRelabel_iff sigma epsilon certificate.trajectory time pair

end

end Boltzmann.HardSphere
