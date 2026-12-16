module

public import Boltzmann.HardSphere.AlexanderExtendedTimeShift
public import Boltzmann.HardSphere.AlexanderFixedTimeNullity

/-!
# The actual extended-flow semigroup and an invariant regular domain

The exact time-translated certificate and source uniqueness give the
semigroup law whenever the initial and restart configurations are regular.
The already proved null-preimage theorem supplies this condition almost
everywhere for each fixed restart time. The observation time is arbitrary
on that same conull set for the original construction representative.

For E-dynamics specifically, its literal non-strict collision gate excludes
grazing on every certificate. Thus the exact well-defined-state set is
forward invariant under the proved restart construction. Selecting that
domain gives a second, almost-everywhere equal raw representative satisfying
the semigroup law everywhere; its null complement has the stationary
fallback and is not falsely supplied with hard-sphere certificates.
Measurability, injectivity, volume preservation and transfer-operator laws
remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

/-- The literal non-strict E-gate excludes grazing on every certified
trajectory, not only on the constructed conull family. -/
theorem ExtendedDynamicsCertificate.hasNoGrazingContact
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) (t : ℝ≥0) :
    HasNoGrazingContact ε (certificate.trajectory t) := by
  intro i j contact hzero
  obtain ⟨ω, hω⟩ := (exists_contactAtNormal_iff_dist_eq
    certificate.diameter_positive _ _).mpr contact.2
  have hc : collisionCoefficient (Boltzmann.velocity (certificate.trajectory t i))
      (Boltzmann.velocity (certificate.trajectory t j)) ω = 0 :=
    (contactNormalVelocityScalar_eq_zero_iff_collisionCoefficient_eq_zero
      certificate.diameter_positive (certificate.trajectory t) i j ω hω).mp hzero
  have strict := certificate.enabled_collisionCoefficient_lt_zero t
    (show PrecollisionalAt ε certificate.trajectory t i j ω from
      ⟨contact.1, hω, le_of_eq hc⟩) rfl
  exact (ne_of_lt strict) hc

/-- Existence already implies uniqueness for E-dynamics: its own
non-strict gate supplies the nongrazing reference used in the comparison
theorem. This does not assert existence at every ambient state. -/
theorem ExtendedDynamicsCertificate.wellDefinedAt
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) :
    ExtendedDynamicsWellDefinedAt ε Z :=
  certificate.wellDefinedAt_of_nongrazing (fun t _ => certificate.hasNoGrazingContact t)

/-- The exact well-defined E-domain, rather than the larger computational
exceptional set that deliberately removes incoming contacts. Its nullity
comes from the already constructed almost-everywhere dynamics. -/
def alexanderExtendedInvariantRegularRealization
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ModifiedDynamicsRegularRealization ε (extendedGoverningProperty d N ε) :=
  ModifiedDynamicsRegularRealization.of_wellDefinedAE
    (extendedDynamicsWellDefinedAE_of_dimension_diameter hd hε)

/-- The invariant-domain raw representative is the identity at time zero,
both on the physical domain and on its stationary exceptional complement. -/
theorem alexanderExtendedInvariantFlowMap_zero
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Z : Boltzmann.Configuration d N) :
    (alexanderExtendedInvariantRegularRealization hd hε).flowMap 0 Z = Z :=
  ModifiedDynamicsRegularRealization.trajectory_zero _ Z

/-- Source uniqueness gives the E-flow law at every later observation time
when the two actual input configurations are in the certified domain. -/
theorem ModifiedDynamicsRegularRealization.extendedFlowMap_add_of_regular
    {d N : ℕ} {ε : ℝ}
    (realization : ModifiedDynamicsRegularRealization ε (extendedGoverningProperty d N ε))
    (s : ℝ≥0) {Z : Boltzmann.Configuration d N}
    (regular : Z ∉ realization.exceptional)
    (restart_regular : realization.flowMap s Z ∉ realization.exceptional)
    (t : ℝ≥0) :
    realization.flowMap (t + s) Z = realization.flowMap t (realization.flowMap s Z) := by
  let certificate := realization.certificate Z regular
  have hflow (u : ℝ≥0) : realization.flowMap u Z = certificate.trajectory u := by
    change realization.extendTrajectory (fun initial _ => initial) Z u = _
    rw [realization.extendTrajectory_eq_certificate _ regular]
  rw [hflow s] at restart_regular ⊢
  have heq := realization.trajectory_unique (certificate.trajectory s) restart_regular
    (ExtendedDynamicsCertificate.timeShift certificate s)
  rw [hflow (t + s)]
  change certificate.trajectory (t + s) =
    realization.extendTrajectory (fun initial _ => initial) (certificate.trajectory s) t
  rw [realization.extendTrajectory_eq_certificate _ restart_regular, ← heq]
  simp only [ExtendedDynamicsCertificate.timeShift_trajectory, add_comm]

/-- For each fixed restart time, the actual constructed E-flow satisfies
the semigroup identity almost everywhere, simultaneously for all later
observation times. This is not an all-state claim about the exceptional
fallback and not an interchange of the `s` and almost-everywhere quantifiers. -/
theorem ae_alexanderExtendedFlowMap_add
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (s : ℝ≥0) :
    let realization := alexanderModifiedDynamicsRegularRealization hd hε
      (extendedGoverningProperty d N ε)
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume, ∀ t : ℝ≥0,
      realization.flowMap (t + s) Z = realization.flowMap t (realization.flowMap s Z) := by
  let realization := alexanderModifiedDynamicsRegularRealization hd hε
    (extendedGoverningProperty d N ε)
  have restart_null : volume (realization.flowMap s ⁻¹' realization.exceptional) = 0 :=
    volume_preimage_alexanderModifiedFlow_of_null hd hε
      (extendedGoverningProperty d N ε) s realization.exceptional_null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null,
    measure_eq_zero_iff_ae_notMem.mp restart_null] with Z regular restart_regular
  exact realization.extendedFlowMap_add_of_regular s regular restart_regular

/-- Unlike the larger construction exceptional set, the exact certified
E-domain is forward invariant, including incoming collision states. -/
theorem alexanderExtendedInvariantRegularRealization_restart_regular
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    {Z : Boltzmann.Configuration d N}
    (regular : Z ∉ (alexanderExtendedInvariantRegularRealization hd hε).exceptional)
    (s : ℝ≥0) :
    (alexanderExtendedInvariantRegularRealization hd hε).flowMap s Z ∉
      (alexanderExtendedInvariantRegularRealization hd hε).exceptional := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  let certificate := realization.certificate Z regular
  have hflow : realization.flowMap s Z = certificate.trajectory s := by
    change realization.extendTrajectory (fun initial _ => initial) Z s = _
    rw [realization.extendTrajectory_eq_certificate _ regular]
  change ¬ ¬ ExtendedDynamicsWellDefinedAt ε (realization.flowMap s Z)
  rw [hflow]
  exact not_not_intro (ExtendedDynamicsCertificate.wellDefinedAt
    (ExtendedDynamicsCertificate.timeShift certificate s))

/-- A genuine all-state raw E-semigroup representative. On the exact
well-defined domain this is the unique physical flow; on its null
complement every time map is the identity. No certificate is asserted on
that complement, and no measurability or measure-preservation is inferred. -/
theorem alexanderExtendedInvariantFlowMap_add
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (s t : ℝ≥0) (Z : Boltzmann.Configuration d N) :
    let realization := alexanderExtendedInvariantRegularRealization hd hε
    realization.flowMap (t + s) Z = realization.flowMap t (realization.flowMap s Z) := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  by_cases regular : Z ∉ realization.exceptional
  · exact realization.extendedFlowMap_add_of_regular s regular
      (alexanderExtendedInvariantRegularRealization_restart_regular hd hε regular s) t
  · have exceptional : Z ∈ realization.exceptional := not_not.mp regular
    change realization.flowMap (t + s) Z = realization.flowMap t (realization.flowMap s Z)
    have hfixed (u : ℝ≥0) : realization.flowMap u Z = Z := by
      change realization.extendTrajectory (fun initial _ => initial) Z u = Z
      simp only [ModifiedDynamicsRegularRealization.extendTrajectory, dite_eq_left exceptional]
    rw [hfixed (t + s), hfixed s, hfixed t]

/-- The invariant-domain representative agrees with the originally
constructed regular representative almost everywhere at each fixed time. -/
theorem alexanderExtendedInvariantFlowMap_ae_eq
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0) :
    (alexanderExtendedInvariantRegularRealization hd hε).flowMap t =ᵐ[volume]
      (alexanderModifiedDynamicsRegularRealization hd hε
        (extendedGoverningProperty d N ε)).flowMap t :=
  ModifiedDynamicsRegularRealization.flowMap_ae_eq _ _ t

end Boltzmann.HardSphere
