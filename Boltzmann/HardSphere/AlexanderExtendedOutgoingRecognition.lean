module

public import Boltzmann.HardSphere.AlexanderExtendedIncomingRecognition

/-!
# Recognizing the actual outgoing E flight on its open chronology

The selected reflection is an actual event, not a supplied branch witness.
If another event occurred before the observation, the least such actual
event would be reached by the selected outgoing affine flight. The genuine
enabled-contact exclusion contradicts that event. Overlaps and transparent
outgoing contacts of other pairs remain permitted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped NNReal

/-- Across an actual event-free open gap, the incoming observation is
the free transport of the actual reflected source state. The collision
clock may be zero; the observation may itself be another collision. -/
theorem forwardFreeTransport_eq_collisionUpdate_of_gap
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (hε : 0 < ε) (admissible : AdmissibleTrajectory ε γ)
    (flight : FreeFlightTrajectory ε γ)
    {a b : ℝ≥0} (gap : CollisionFreeInterval ε γ a b)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ a i j ω) :
    γ b = configurationFreeTransport ((b : ℝ) - (a : ℝ))
      (configurationCollisionUpdate (γ a) i j ω) := by
  have data := collisionAtPair_backward_data hε admissible flight gap collision
  have backward := data.2.2
  rw [data.1] at backward
  have reflected := congrArg (fun W : Boltzmann.Configuration d N =>
    configurationCollisionUpdate W i j ω) backward
  rw [configurationCollisionUpdate_twice _ _ _ _ collision.precollisional.1
    collision.precollisional.2.1.2] at reflected
  funext k
  have same := congrArg (freeTransport ((b : ℝ) - (a : ℝ))) (congrFun reflected k)
  change freeTransport ((b : ℝ) - (a : ℝ))
    (freeTransport (-((b : ℝ) - (a : ℝ))) (γ b k)) = _ at same
  rw [← freeTransport_add, add_neg_cancel, freeTransport_zero] at same
  exact same

/-- The actual outgoing affine candidate has no E-enabled contact at
any positive time through the observation. The selected pair uses strict
post-reflection separation; other pairs use the full E gate. -/
theorem extendedOneCollisionChronologyDomain_noEnabled_after
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ extendedOneCollisionChronologyDomain ε T i j)
    {s : ℝ} (positive : 0 < s) (before : s ≤ T - oneCollisionTime ε i j Z) :
    configurationFreeTransport s (configurationCollisionUpdate
      (configurationFreeTransport (oneCollisionTime ε i j Z) Z) i j
      (oneCollisionNormal ε i j Z)) ∉ extendedEnabledContactLocus d N ε := by
  rintro ⟨k, l, contact, scalar⟩
  by_cases selected : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
  · have separated := oneCollisionDomain_selected_separated_after domain.1 i j domain.2.1 Z
      domain.2.2.2.1 s positive
    rcases selected with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (ne_of_gt separated) contact.2
    · exact (ne_of_gt separated) (by simpa only [Boltzmann.position, dist_comm] using contact.2)
  · have length : 0 < T - oneCollisionTime ε i j Z :=
      sub_pos.mpr domain.2.2.2.1.2.2.2
    have parameter : s / (T - oneCollisionTime ε i j Z) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg positive.le length.le, (div_le_one length).mpr before⟩
    have excluded := (domain.2.2.2.2 (s / (T - oneCollisionTime ε i j Z)) parameter).2
    have same : oneCollisionOutgoingFlight ε T i j Z
        (s / (T - oneCollisionTime ε i j Z)) =
        configurationFreeTransport s (configurationCollisionUpdate
          (configurationFreeTransport (oneCollisionTime ε i j Z) Z) i j
          (oneCollisionNormal ε i j Z)) := by
      simp only [oneCollisionOutgoingFlight, div_mul_cancel₀ _ length.ne']
    rw [same] at excluded
    exact excluded (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨l, contact, scalar, selected⟩⟩)

/-- No second actual collision occurs after the selected root through
the observation. Actual finite collision carriers come from the proved
BFK theorem; neither a collision-word nor a finiteness premise is added. -/
theorem ExtendedDynamicsCertificate.oneCollisionChronology_noCollision_after
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z)
    (domain : Z ∈ extendedOneCollisionChronologyDomain ε T i j) :
    ∀ b : ℝ≥0, oneCollisionTime ε i j Z < (b : ℝ) → (b : ℝ) ≤ T →
      ¬ CollisionAt ε certificate.trajectory b := by
  classical
  let a : ℝ≥0 := ⟨oneCollisionTime ε i j Z, domain.2.2.2.1.2.2.1.le⟩
  have selected := certificate.oneCollisionChronology_collision domain
  have phase := certificate.oneCollisionChronology_incoming domain a le_rfl
  intro b after before collision
  have finite := certificate.satisfiesBFKCollisionBound.collisionTimesFinite
  let events := finite.toFinset.filter (fun u => a < u)
  have memberB : b ∈ events := Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr collision, after⟩
  have nonempty : events.Nonempty := ⟨b, memberB⟩
  let c := events.min' nonempty
  have member := Finset.mem_filter.mp (events.min'_mem nonempty)
  have event : CollisionAt ε certificate.trajectory c := finite.mem_toFinset.mp member.1
  have gap : CollisionFreeInterval ε certificate.trajectory a c := by
    refine ⟨member.2, Set.disjoint_left.mpr ?_⟩
    intro u between actual
    have earlier := events.min'_le u
      (Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr actual, between.1⟩)
    exact (not_lt_of_ge earlier) between.2
  have atC := forwardFreeTransport_eq_collisionUpdate_of_gap certificate.diameter_positive
    certificate.admissible certificate.freeFlightTrajectory gap selected
  rw [phase] at atC
  have enabled := (certificate.collisionAt_iff_mem_enabledContactLocus c).mp event
  rw [atC] at enabled
  apply extendedOneCollisionChronologyDomain_noEnabled_after domain
    (sub_pos.mpr (show oneCollisionTime ε i j Z < (c : ℝ) from member.2)) _ enabled
  have upper : (c : ℝ) ≤ (b : ℝ) := events.min'_le b memberB
  exact sub_le_sub_right (upper.trans before) _

/-- Every actual outgoing phase in the window equals the selected
elastic-update flight, including the incoming observation endpoint. -/
theorem ExtendedDynamicsCertificate.oneCollisionChronology_outgoing
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z)
    (domain : Z ∈ extendedOneCollisionChronologyDomain ε T i j)
    (b : ℝ≥0) (after : oneCollisionTime ε i j Z < (b : ℝ)) (before : (b : ℝ) ≤ T) :
    certificate.trajectory b = configurationFreeTransport
      ((b : ℝ) - oneCollisionTime ε i j Z) (configurationCollisionUpdate
        (configurationFreeTransport (oneCollisionTime ε i j Z) Z) i j
        (oneCollisionNormal ε i j Z)) := by
  let a : ℝ≥0 := ⟨oneCollisionTime ε i j Z, domain.2.2.2.1.2.2.1.le⟩
  have gap : CollisionFreeInterval ε certificate.trajectory a b := by
    refine ⟨after, Set.disjoint_left.mpr ?_⟩
    intro u between actual
    exact certificate.oneCollisionChronology_noCollision_after domain u between.1
      (le_trans (show (u : ℝ) ≤ (b : ℝ) from between.2.le) before) actual
  have phase := forwardFreeTransport_eq_collisionUpdate_of_gap certificate.diameter_positive
    certificate.admissible certificate.freeFlightTrajectory gap
    (certificate.oneCollisionChronology_collision domain)
  rw [certificate.oneCollisionChronology_incoming domain a le_rfl] at phase
  exact phase

/-- The actual full E observation is the genuine one-collision branch
on the overlap-permitting chronology, without a supplied realization. -/
theorem ExtendedDynamicsCertificate.oneCollisionChronology_endpoint
    {d N : ℕ} {ε : ℝ} {T : ℝ≥0} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z)
    (domain : Z ∈ extendedOneCollisionChronologyDomain ε (T : ℝ) i j) :
    certificate.trajectory T = oneCollisionBranch ε (T : ℝ) i j Z := by
  have selected := oneCollisionDomain_precollisional domain.1 i j Z domain.2.2.2.1
  rw [oneCollisionBranch_eq_of_strictContact domain.1 Z i j domain.2.1
    (oneCollisionNormal ε i j Z) selected.1.1 selected.2
    domain.2.2.2.1.2.2.1 domain.2.2.2.1.2.2.2]
  exact certificate.oneCollisionChronology_outgoing domain T domain.2.2.2.1.2.2.2 le_rfl

end Boltzmann.HardSphere
