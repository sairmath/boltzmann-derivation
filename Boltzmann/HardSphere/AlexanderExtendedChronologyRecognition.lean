module

public import Boltzmann.HardSphere.AlexanderExtendedOutgoingRecognition

/-!
# Deriving E chronology membership from actual trajectory windows

The zero-collision test is derived from an actual closed event-free window.
The one-collision test is derived from one actual interior event and the
actual absence of all other events in the window. Geometric unordered-pair
uniqueness is retained at the event, including its outgoing endpoint; it
is available on the proved conull constructed trajectories, not imposed
as a new global physics axiom. This file does not assert a conull cover.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Every actual closed event-free E window belongs to the geometric
free-flight domain. Outgoing contacts and overlaps are permitted. -/
theorem ExtendedDynamicsCertificate.mem_freeFlightDomain_of_noCollision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) (T : ℝ≥0)
    (none : ∀ s ≤ T, ¬ CollisionAt ε certificate.trajectory s) :
    Z ∈ extendedFreeFlightDomain ε T := by
  intro s bounds enabled
  let a : ℝ≥0 := ⟨s, bounds.1⟩
  have phase := forwardFreeTransport_eq_of_noCollision certificate.admissible
    certificate.freeFlightTrajectory a (fun u hu => none u (hu.le.trans bounds.2))
  rw [certificate.initial] at phase
  have actual : certificate.trajectory a ∈ extendedEnabledContactLocus d N ε := by
    rw [phase]
    exact enabled
  exact none a bounds.2 ((certificate.collisionAt_iff_mem_enabledContactLocus a).mpr actual)

private theorem other_enabled_implies_enabled
    {d N : ℕ} {ε : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (member : Z ∈ extendedOtherEnabledContactLocus ε i j) :
    Z ∈ extendedEnabledContactLocus d N ε := by
  simp only [extendedOtherEnabledContactLocus, Set.mem_iUnion, Set.mem_ofPred_eq] at member
  obtain ⟨k, l, contact, scalar, _⟩ := member
  exact ⟨k, l, contact, scalar⟩

private theorem not_other_enabled_of_unique_positions
    {d N : ℕ} {ε : ℝ} {i j : Fin N} {Z W : Boltzmann.Configuration d N}
    (unique : HasUniqueContactPair ε Z) (selected : ActiveContact ε Z i j)
    (positions : ∀ k, (W k).1 = (Z k).1) :
    W ∉ extendedOtherEnabledContactLocus ε i j := by
  intro member
  simp only [extendedOtherEnabledContactLocus, Set.mem_iUnion, Set.mem_ofPred_eq] at member
  obtain ⟨k, l, contact, _, other⟩ := member
  have actual : dist (Z k).1 (Z l).1 = ε := by
    have equality : dist (W k).1 (W l).1 = ε := contact.2
    rwa [positions k, positions l] at equality
  exact other (unique k l i j contact.1 selected.1 actual selected.2)

/-- A unique actual interior event, with no other events on the closed
window, yields the full geometric E chronology. The source unordered-pair
uniqueness excludes other contacts at BOTH event endpoint values; all
remaining exclusions follow from the actual governing iff and free flight.
Neither chronology membership nor a branch equality is a premise. -/
theorem ExtendedDynamicsCertificate.mem_oneCollisionChronology_of_unique_event
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) {a T : ℝ≥0}
    (positive : 0 < a) (interior : a < T)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε certificate.trajectory a i j ω)
    (onlyEvent : ∀ s ≤ T, CollisionAt ε certificate.trajectory s → s = a)
    (unique : HasUniqueContactPair ε (certificate.trajectory a)) :
    Z ∈ extendedOneCollisionChronologyDomain ε (T : ℝ) i j := by
  have prefixPhase (s : ℝ≥0) (before : s ≤ a) :
      certificate.trajectory s = configurationFreeTransport (s : ℝ) Z := by
    have phase := forwardFreeTransport_eq_of_noCollision certificate.admissible
      certificate.freeFlightTrajectory s (fun u hu actual =>
        (ne_of_lt (hu.trans_le before))
          (onlyEvent u (hu.le.trans (before.trans interior.le)) actual))
    simpa only [certificate.initial] using phase
  have phaseA := prefixPhase a le_rfl
  have contact := collision.precollisional.2.1
  have incoming := collisionCoefficient_lt_zero_of_collisionAtPair certificate.admissible collision
  rw [phaseA] at contact incoming
  have data := oneCollision_data_of_strictContact certificate.diameter_positive Z i j ω
    contact incoming positive interior
  have selected : ActiveContact ε (certificate.trajectory a) i j :=
    ⟨collision.precollisional.1,
      contactAtNormal_dist certificate.diameter_positive.le collision.precollisional.2.1⟩
  have suffix (s : ℝ≥0) (after : a < s) (before : s ≤ T) :
      certificate.trajectory s = configurationFreeTransport ((s : ℝ) - (a : ℝ))
        (configurationCollisionUpdate (certificate.trajectory a) i j ω) := by
    apply forwardFreeTransport_eq_collisionUpdate_of_gap certificate.diameter_positive
      certificate.admissible certificate.freeFlightTrajectory _ collision
    refine ⟨after, Set.disjoint_left.mpr ?_⟩
    intro u between actual
    exact (ne_of_gt between.1) (onlyEvent u (between.2.le.trans before) actual)
  refine ⟨certificate.diameter_positive, collision.precollisional.1,
    show (0 : ℝ) < (T : ℝ) from positive.trans interior, data.2.2, ?_⟩
  intro u bounds
  constructor
  · let s : ℝ≥0 := ⟨u * (a : ℝ), mul_nonneg bounds.1 a.property⟩
    have before : s ≤ a := by
      change u * (a : ℝ) ≤ (a : ℝ)
      exact mul_le_of_le_one_left (NNReal.coe_nonneg a) bounds.2
    have flight : oneCollisionIncomingFlight ε i j Z u = certificate.trajectory s := by
      rw [prefixPhase s before]
      simp only [oneCollisionIncomingFlight, data.1]
      rfl
    rw [flight]
    by_cases atEvent : s = a
    · rw [atEvent]
      exact not_other_enabled_of_unique_positions unique selected (fun _ => rfl)
    · intro enabled
      exact atEvent (onlyEvent s (before.trans interior.le)
        ((certificate.collisionAt_iff_mem_enabledContactLocus s).mpr
          (other_enabled_implies_enabled enabled)))
  · let v : ℝ := u * ((T : ℝ) - (a : ℝ))
    have nonnegative : 0 ≤ v := mul_nonneg bounds.1 (sub_nonneg.mpr interior.le)
    have before : v ≤ (T : ℝ) - (a : ℝ) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right bounds.2 (sub_nonneg.mpr (show (a : ℝ) ≤ (T : ℝ) from interior.le))
    have flight : oneCollisionOutgoingFlight ε (T : ℝ) i j Z u =
        configurationFreeTransport v (configurationCollisionUpdate (certificate.trajectory a) i j ω) := by
      rw [phaseA]
      simp only [oneCollisionOutgoingFlight, data.1, data.2.1, v]
    rw [flight]
    by_cases zero : v = 0
    · rw [zero]
      apply not_other_enabled_of_unique_positions unique selected
      intro k
      simpa only [configurationFreeTransport, Boltzmann.Kinetic.freeTransport_zero, Boltzmann.position] using
        position_configurationCollisionUpdate (certificate.trajectory a) i j k ω collision.precollisional.1
    · have strictlyPositive : 0 < v := lt_of_le_of_ne nonnegative (Ne.symm zero)
      let s : ℝ≥0 := ⟨(a : ℝ) + v, add_nonneg a.property nonnegative⟩
      have after : a < s := by change (a : ℝ) < (a : ℝ) + v; linarith
      have upper : s ≤ T := by change (a : ℝ) + v ≤ (T : ℝ); linarith
      have phase := suffix s after upper
      have difference : (s : ℝ) - (a : ℝ) = v := by
        change (a : ℝ) + v - (a : ℝ) = v
        ring
      rw [difference] at phase
      rw [← phase]
      intro enabled
      exact (ne_of_gt after) (onlyEvent s upper
        ((certificate.collisionAt_iff_mem_enabledContactLocus s).mpr
          (other_enabled_implies_enabled enabled)))

end Boltzmann.HardSphere
