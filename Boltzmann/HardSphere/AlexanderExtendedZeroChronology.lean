module

public import Boltzmann.HardSphere.AlexanderExtendedFiniteFibers

/-!
# The actual E no-collision chronology on a compact time window

The domain excludes only E-enabled incoming contacts, not all contacts
and not overlaps. Its openness follows from the closed non-strict enabled
locus and compactness of the literal free-flight interval. Recognition
uses the least actual collision and the proved incoming free-flight law.
No caller supplies branch equality or a measurable selection premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter MeasureTheory Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- The actual incoming phase is free transport of the initial phase when
there are no actual collisions strictly before it. -/
theorem forwardFreeTransport_eq_of_noCollision
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (flight : FreeFlightTrajectory ε γ)
    (T : ℝ≥0) (none : ∀ t < T, ¬ CollisionAt ε γ t) :
    γ T = configurationFreeTransport (T : ℝ) (γ 0) := by
  have backward := backwardFreeTransport_eq_initial_of_noCollision admissible flight T none
  funext i
  have same := congrArg (freeTransport (T : ℝ)) (congrFun backward i)
  change freeTransport (T : ℝ) (freeTransport (-(T : ℝ)) (γ T i)) = _ at same
  rw [← freeTransport_add, add_neg_cancel, freeTransport_zero] at same
  exact same

/-- Exact E-enabled-contact exclusion on the entire closed free-flight
window. Outgoing transparent contacts and initial overlaps are permitted. -/
def extendedFreeFlightDomain {d N : ℕ} (ε : ℝ) (T : ℝ≥0) :
    Set (Boltzmann.Configuration d N) :=
  {Z | ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
    configurationFreeTransport s Z ∉ extendedEnabledContactLocus d N ε}

set_option maxHeartbeats 1000000 in
/-- Compactness upgrades pointwise enabled-contact exclusion to an open
condition on initial states. The non-strict gate, including grazing, is
kept closed rather than replaced by a strict surrogate. -/
theorem isOpen_extendedFreeFlightDomain {d N : ℕ} (ε : ℝ) (T : ℝ≥0) :
    IsOpen (extendedFreeFlightDomain (d := d) (N := N) ε T) := by
  have joint : Continuous (fun p : Boltzmann.Configuration d N × ℝ =>
      configurationFreeTransport p.2 p.1) := by
    apply continuous_pi
    intro i
    have particle : Continuous (fun p : Boltzmann.Configuration d N × ℝ => p.1 i) :=
      (continuous_apply i).comp continuous_fst
    exact (particle.fst.add (continuous_snd.smul particle.snd)).prodMk particle.snd
  apply isOpen_iff_mem_nhds.mpr
  intro Z domain
  change ∀ᶠ W in 𝓝 Z, ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
    configurationFreeTransport s W ∉ extendedEnabledContactLocus d N ε
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  exact (joint.continuousAt (x := (Z, s))).preimage_mem_nhds
    ((isClosed_extendedEnabledContactLocus d N ε).isOpen_compl.mem_nhds (domain s hs))

/-- The geometric E free-flight test excludes every actual event on the
same closed horizon. The first actual collision would agree with the
tested free flight and would contradict its enabled-contact exclusion. -/
theorem ExtendedDynamicsCertificate.not_collisionAt_of_freeFlightDomain
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) {T : ℝ≥0}
    (domain : Z ∈ extendedFreeFlightDomain ε T) :
    ∀ t ≤ T, ¬ CollisionAt ε certificate.trajectory t := by
  classical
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
  exact domain (a : ℝ) ⟨a.property,
    show (a : ℝ) ≤ (T : ℝ) from
      (s.min'_le t (finite.mem_toFinset.mpr collision)).trans before⟩ enabled

/-- The geometric E chronology recognizes the actual flow formula for
every given source certificate, including the full observation endpoint. -/
theorem ExtendedDynamicsCertificate.eq_freeTransport_of_freeFlightDomain
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) {T : ℝ≥0}
    (domain : Z ∈ extendedFreeFlightDomain ε T) :
    ∀ t ≤ T, certificate.trajectory t = configurationFreeTransport (t : ℝ) Z := by
  intro t before
  have phase := forwardFreeTransport_eq_of_noCollision certificate.admissible
    certificate.freeFlightTrajectory t (fun u hu =>
      certificate.not_collisionAt_of_freeFlightDomain domain u (hu.le.trans before))
  simpa only [certificate.initial] using phase

/-- The invariant E representative has the genuine free-shear value on
the displayed geometric domain at every physically regular input. -/
theorem alexanderExtendedInvariantFlowMap_eq_freeTransport_of_domain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0)
    {Z : Boltzmann.Configuration d N} (domain : Z ∈ extendedFreeFlightDomain ε T)
    (regular : Z ∉ (alexanderExtendedInvariantRegularRealization hd hε).exceptional) :
    (alexanderExtendedInvariantRegularRealization hd hε).flowMap T Z =
      configurationFreeTransport (T : ℝ) Z := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  let certificate : ExtendedDynamicsCertificate ε Z := realization.certificate Z regular
  change realization.extendTrajectory (fun initial _ => initial) Z T = _
  rw [realization.extendTrajectory_eq_certificate _ regular]
  exact certificate.eq_freeTransport_of_freeFlightDomain domain T le_rfl

/-- On the full open no-enabled-contact domain, the SAME actual raw
E-flow agrees almost everywhere with the physical free shear. -/
theorem ae_alexanderExtendedInvariantFlowMap_eq_freeTransport_on_domain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    (alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap T =ᵐ[
      volume.restrict (extendedFreeFlightDomain ε T)] configurationFreeTransport (T : ℝ) := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  have regular : ∀ᵐ Z : Boltzmann.Configuration d N
      ∂volume.restrict (extendedFreeFlightDomain ε T), Z ∉ realization.exceptional :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null)
  filter_upwards [regular, ae_restrict_mem (isOpen_extendedFreeFlightDomain ε T).measurableSet]
    with Z good domain
  exact alexanderExtendedInvariantFlowMap_eq_freeTransport_of_domain hd hε T domain good

end Boltzmann.HardSphere
