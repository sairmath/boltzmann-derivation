module

public import Boltzmann.HardSphere.AlexanderExtendedOneChronology
public import Boltzmann.HardSphere.AlexanderOneCollisionSeparation

/-!
# Recognizing the actual incoming E collision on its open chronology

The candidate affine flight excludes only E-enabled contacts, permitting
overlaps and outgoing transparent contacts. A least-actual-event argument
recognizes the entire incoming phase prefix. The literal non-strict E gate
then supplies the selected actual collision, with its oriented normal.
This is not yet recognition of the outgoing flight or the full endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Excluding E-enabled contacts strictly before a horizon identifies the
actual phase through its incoming endpoint, even when that endpoint is
itself a collision. Finiteness is proved for the given E certificate. -/
theorem ExtendedDynamicsCertificate.eq_freeTransport_of_noEnabled_before
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) (T : ℝ≥0)
    (excluded : ∀ s : ℝ≥0, s < T →
      configurationFreeTransport (s : ℝ) Z ∉ extendedEnabledContactLocus d N ε) :
    ∀ t ≤ T, certificate.trajectory t = configurationFreeTransport (t : ℝ) Z := by
  classical
  have none : ∀ t < T, ¬ CollisionAt ε certificate.trajectory t := by
    intro t before collision
    have finite := certificate.satisfiesBFKCollisionBound.collisionTimesFinite
    let s := finite.toFinset
    have nonempty : s.Nonempty := ⟨t, finite.mem_toFinset.mpr collision⟩
    let a := s.min' nonempty
    have member : a ∈ s := s.min'_mem nonempty
    have event : CollisionAt ε certificate.trajectory a := finite.mem_toFinset.mp member
    have earliest : ∀ u < a, ¬ CollisionAt ε certificate.trajectory u := by
      intro u before eventU
      exact (not_lt_of_ge (s.min'_le u (finite.mem_toFinset.mpr eventU))) before
    have phase := forwardFreeTransport_eq_of_noCollision certificate.admissible
      certificate.freeFlightTrajectory a earliest
    rw [certificate.initial] at phase
    have enabled := (certificate.collisionAt_iff_mem_enabledContactLocus a).mp event
    rw [phase] at enabled
    exact excluded a ((s.min'_le t (finite.mem_toFinset.mpr collision)).trans_lt before) enabled
  intro t before
  have phase := forwardFreeTransport_eq_of_noCollision certificate.admissible
    certificate.freeFlightTrajectory t (fun u hu => none u (hu.trans_le before))
  simpa only [certificate.initial] using phase

/-- Before the selected strict incoming root, the geometric E chronology
has no enabled pair. The selected pair uses actual smaller-root separation;
all other unordered pairs use the genuine E gate, not nonoverlap. -/
theorem extendedOneCollisionChronologyDomain_noEnabled_before
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ extendedOneCollisionChronologyDomain ε T i j)
    {s : ℝ} (nonnegative : 0 ≤ s) (before : s < oneCollisionTime ε i j Z) :
    configurationFreeTransport s Z ∉ extendedEnabledContactLocus d N ε := by
  rintro ⟨k, l, contact, scalar⟩
  by_cases selected : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
  · have separated := oneCollisionDomain_selected_separated_before domain.1 i j Z
      domain.2.2.2.1 s before
    rcases selected with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (ne_of_gt separated) contact.2
    · exact (ne_of_gt separated) (by simpa only [Boltzmann.position, dist_comm] using contact.2)
  · have positive : 0 < oneCollisionTime ε i j Z := domain.2.2.2.1.2.2.1
    have parameter : s / oneCollisionTime ε i j Z ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg nonnegative positive.le, (div_le_one positive).mpr before.le⟩
    have excluded := (domain.2.2.2.2 (s / oneCollisionTime ε i j Z) parameter).1
    have same : oneCollisionIncomingFlight ε i j Z (s / oneCollisionTime ε i j Z) =
        configurationFreeTransport s Z := by
      simp only [oneCollisionIncomingFlight, div_mul_cancel₀ _ positive.ne']
    rw [same] at excluded
    exact excluded (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨l, contact, scalar, selected⟩⟩)

/-- The geometric E one-collision domain recognizes the actual incoming
phase prefix, including the selected incoming event value. -/
theorem ExtendedDynamicsCertificate.oneCollisionChronology_incoming
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z)
    (domain : Z ∈ extendedOneCollisionChronologyDomain ε T i j) :
    ∀ t : ℝ≥0, (t : ℝ) ≤ oneCollisionTime ε i j Z →
      certificate.trajectory t = configurationFreeTransport (t : ℝ) Z := by
  let a : ℝ≥0 := ⟨oneCollisionTime ε i j Z, domain.2.2.2.1.2.2.1.le⟩
  exact certificate.eq_freeTransport_of_noEnabled_before a
    (fun s hs => extendedOneCollisionChronologyDomain_noEnabled_before domain s.property hs)

/-- The selected root is an actual E collision of the selected physical
pair with the literal branch normal. The gate and positive-diameter normal
uniqueness supply this conclusion; no collision-event premise is assumed. -/
theorem ExtendedDynamicsCertificate.oneCollisionChronology_collision
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z)
    (domain : Z ∈ extendedOneCollisionChronologyDomain ε T i j) :
    let a : ℝ≥0 := ⟨oneCollisionTime ε i j Z, domain.2.2.2.1.2.2.1.le⟩
    CollisionAtPair ε certificate.trajectory a i j (oneCollisionNormal ε i j Z) := by
  let a : ℝ≥0 := ⟨oneCollisionTime ε i j Z, domain.2.2.2.1.2.2.1.le⟩
  have phase := certificate.oneCollisionChronology_incoming domain a le_rfl
  have selected := oneCollisionDomain_precollisional domain.1 i j Z domain.2.2.2.1
  have precollision : PrecollisionalAt ε certificate.trajectory a i j
      (oneCollisionNormal ε i j Z) := by
    refine ⟨domain.2.1, ?_⟩
    rw [phase]
    exact selected.1
  obtain ⟨ν, event⟩ := (certificate.exists_collisionAtPair_iff_precollisional a domain.2.1).mpr
    ⟨oneCollisionNormal ε i j Z, precollision⟩
  have normal : ν = oneCollisionNormal ε i j Z :=
    contactAtNormal_normal_unique certificate.diameter_positive.ne'
      event.precollisional.2.1 precollision.2.1
  simpa only [normal] using event

end Boltzmann.HardSphere
