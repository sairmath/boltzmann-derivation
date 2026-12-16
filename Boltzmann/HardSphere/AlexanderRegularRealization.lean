module

public import Boltzmann.HardSphere.AlexanderExceptionalSet

/-!
# Regular-domain realizations for Alexander's almost-everywhere theorem

Proposition 4.5(1) supplies certified unique trajectories almost everywhere,
not at every initial configuration.  In particular,
`not_nonempty_extendedDynamicsRealization_of_two_le` proves that the old
total-certified E-realization interface is uninhabited for two or more
particles: it demands a certificate at a stationary grazing contact.

This module supplies the regular-domain interface that an Alexander proof
can construct.  A certificate and uniqueness are required only off an
explicit null exceptional set.  Raw trajectories may be extended in any
way on that set, and all such extensions agree almost everywhere as entire
trajectories, not just separately at each time.  Existence of this interface
is proved equivalent to the existing `ModifiedDynamicsWellDefinedAE`
statement; the equivalence does not prove that statement.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- Certified unique modified trajectories on an explicit conull set.
No certificate or governing-law claim is imposed on exceptional states. -/
structure ModifiedDynamicsRegularRealization {d N : ℕ} (epsilon : ℝ)
    (Pro : ModifiedGoverningProperty d N epsilon) where
  exceptional : Set (Boltzmann.Configuration d N)
  exceptional_null : volume exceptional = 0
  certificate : ∀ z, z ∉ exceptional → ModifiedDynamicsCertificate epsilon Pro z
  trajectory_unique : ∀ z (hz : z ∉ exceptional)
    (other : ModifiedDynamicsCertificate epsilon Pro z),
    other.trajectory = (certificate z hz).trajectory

namespace ModifiedDynamicsRegularRealization

variable {d N : ℕ} {epsilon : ℝ}
variable {Pro : ModifiedGoverningProperty d N epsilon}

/-- The regular-domain realization proves the exact well-definedness
predicate at each nonexceptional initial state. -/
theorem wellDefinedAt (realization : ModifiedDynamicsRegularRealization epsilon Pro)
    {z : Boltzmann.Configuration d N} (hz : z ∉ realization.exceptional) :
    ModifiedDynamicsWellDefinedAt epsilon Pro z :=
  ⟨realization.certificate z hz, realization.trajectory_unique z hz⟩

/-- A regular-domain realization supplies the source's ambient
almost-everywhere well-definedness statement. -/
theorem wellDefinedAE (realization : ModifiedDynamicsRegularRealization epsilon Pro) :
    ModifiedDynamicsWellDefinedAE epsilon Pro := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null] with z hz
  exact realization.wellDefinedAt hz

/-- An AE well-definedness proof constructs a regular-domain realization by
choosing its unique certified trajectory at each good initial state. -/
def of_wellDefinedAE (wellDefined : ModifiedDynamicsWellDefinedAE epsilon Pro) :
    ModifiedDynamicsRegularRealization epsilon Pro where
  exceptional := {z | ¬ ModifiedDynamicsWellDefinedAt epsilon Pro z}
  exceptional_null := by
    exact ae_iff.mp wellDefined
  certificate z hz := Classical.choose
    (not_not.mp hz : ModifiedDynamicsWellDefinedAt epsilon Pro z)
  trajectory_unique z hz := Classical.choose_spec
    (not_not.mp hz : ModifiedDynamicsWellDefinedAt epsilon Pro z)

/-- Extend the selected trajectory arbitrarily on the exceptional set.  A
fallback is raw data, not a claim that it obeys the hard-sphere laws. -/
def extendTrajectory (realization : ModifiedDynamicsRegularRealization epsilon Pro)
    (fallback : Boltzmann.Configuration d N → RawTrajectory d N)
    (z : Boltzmann.Configuration d N) : RawTrajectory d N := by
  classical
  exact if hz : z ∈ realization.exceptional then fallback z
    else (realization.certificate z hz).trajectory

/-- On good initial states the total extension is the certified trajectory. -/
theorem extendTrajectory_eq_certificate
    (realization : ModifiedDynamicsRegularRealization epsilon Pro)
    (fallback : Boltzmann.Configuration d N → RawTrajectory d N)
    {z : Boltzmann.Configuration d N} (hz : z ∉ realization.exceptional) :
    realization.extendTrajectory fallback z = (realization.certificate z hz).trajectory := by
  simp only [extendTrajectory, dite_eq_right hz]

/-- Two independently chosen conull realizations and arbitrary exceptional
extensions agree almost everywhere as full time-indexed trajectories. -/
theorem extendTrajectory_ae_eq
    (first second : ModifiedDynamicsRegularRealization epsilon Pro)
    (fallbackFirst fallbackSecond : Boltzmann.Configuration d N → RawTrajectory d N) :
    first.extendTrajectory fallbackFirst =ᵐ[volume] second.extendTrajectory fallbackSecond := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp first.exceptional_null,
    measure_eq_zero_iff_ae_notMem.mp second.exceptional_null] with z hfirst hsecond
  rw [first.extendTrajectory_eq_certificate fallbackFirst hfirst,
    second.extendTrajectory_eq_certificate fallbackSecond hsecond]
  exact second.trajectory_unique z hsecond (first.certificate z hfirst)

/-- Every total extension is admissible for almost every initial state. -/
theorem ae_admissible_extendTrajectory
    (realization : ModifiedDynamicsRegularRealization epsilon Pro)
    (fallback : Boltzmann.Configuration d N → RawTrajectory d N) :
    ∀ᵐ z : Boltzmann.Configuration d N ∂volume,
      AdmissibleTrajectory epsilon (realization.extendTrajectory fallback z) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null] with z hz
  rw [realization.extendTrajectory_eq_certificate fallback hz]
  exact (realization.certificate z hz).admissible

/-- Every total extension has the correct initial state almost everywhere. -/
theorem ae_initial_extendTrajectory
    (realization : ModifiedDynamicsRegularRealization epsilon Pro)
    (fallback : Boltzmann.Configuration d N → RawTrajectory d N) :
    ∀ᵐ z : Boltzmann.Configuration d N ∂volume,
      realization.extendTrajectory fallback z 0 = z := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null] with z hz
  rw [realization.extendTrajectory_eq_certificate fallback hz]
  exact (realization.certificate z hz).initial

/-- The stationary fallback gives a canonical raw total representative;
the hard-sphere certificate is still asserted only on the regular set. -/
def trajectory (realization : ModifiedDynamicsRegularRealization epsilon Pro)
    (z : Boltzmann.Configuration d N) : RawTrajectory d N :=
  realization.extendTrajectory (fun initial _ => initial) z

/-- The canonical representative preserves the initial state everywhere,
including on the exceptional set. -/
@[simp]
theorem trajectory_zero (realization : ModifiedDynamicsRegularRealization epsilon Pro)
    (z : Boltzmann.Configuration d N) : realization.trajectory z 0 = z := by
  by_cases hz : z ∈ realization.exceptional
  · simp only [trajectory, extendTrajectory, dite_eq_left hz]
  · rw [trajectory, realization.extendTrajectory_eq_certificate _ hz]
    exact (realization.certificate z hz).initial

/-- The source flow notation applied to the canonical raw representative. -/
def flowMap (realization : ModifiedDynamicsRegularRealization epsilon Pro) (t : ℝ≥0) :
    Boltzmann.Configuration d N → Boltzmann.Configuration d N :=
  fun z => realization.trajectory z t

/-- Regular-domain choices give the same flow map almost everywhere at
each fixed time, as a consequence of full-trajectory uniqueness. -/
theorem flowMap_ae_eq (first second : ModifiedDynamicsRegularRealization epsilon Pro)
    (t : ℝ≥0) : first.flowMap t =ᵐ[volume] second.flowMap t := by
  filter_upwards [first.extendTrajectory_ae_eq second
    (fun initial _ => initial) (fun initial _ => initial)] with z hz
  exact congrFun hz t

/-- Fixed-time collision initial states for the canonical regular-domain
representative.  The real time remains a fixed external parameter. -/
def collisionAtFixedTimeInitialSet
    (realization : ModifiedDynamicsRegularRealization epsilon Pro) (t : ℝ≥0) :
    Set (Boltzmann.Configuration d N) :=
  {z | CollisionAt epsilon (realization.trajectory z) t}

/-- Nullity of fixed-time collisions from a countable local branch cover of
the actual regular-domain flow.  This consumes the branch geometry and
avoids the impossible total-certified E-realization interface. -/
theorem volume_collisionAtFixedTime_of_localBranchCover
    (realization : ModifiedDynamicsRegularRealization epsilon Pro)
    (hepsilon : 0 < epsilon) (t : ℝ≥0)
    {Index : Type*} [Countable Index]
    (domain : Index → Set (Boltzmann.Configuration d N))
    (branch : Index → Boltzmann.Configuration d N → Boltzmann.Configuration d N)
    (nonsingular : ∀ i,
      MeasureTheory.QuasiMeasurePreserving (branch i) (volume.restrict (domain i)) volume)
    (covered : ∀ z, z ∉ realization.exceptional →
      ∃ i, z ∈ domain i ∧ realization.flowMap t z = branch i z) :
    volume (realization.collisionAtFixedTimeInitialSet t) = 0 := by
  apply measure_mono_null _
    (measure_preimage_null_of_countable_localBranchCover volume
      (realization.flowMap t) domain branch nonsingular realization.exceptional_null
      (volume_configurationContactBoundary hepsilon) covered)
  intro z hz
  obtain ⟨i, j, omega, collision⟩ := hz
  exact ⟨i, j, contactAtNormal_dist hepsilon.le collision.precollisional.2.1⟩

end ModifiedDynamicsRegularRealization

/-- The repaired regular-domain interface is exactly equivalent to the
source AE well-definedness predicate.  It adds no new existence premise. -/
theorem nonempty_modifiedDynamicsRegularRealization_iff
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon} :
    Nonempty (ModifiedDynamicsRegularRealization epsilon Pro) ↔
      ModifiedDynamicsWellDefinedAE epsilon Pro := by
  constructor
  · rintro ⟨realization⟩
    exact realization.wellDefinedAE
  · intro wellDefined
    exact ⟨ModifiedDynamicsRegularRealization.of_wellDefinedAE wellDefined⟩

end

end Boltzmann.HardSphere
