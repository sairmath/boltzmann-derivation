module

public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalLeftAffine

/-!
# Incoming recovery and backward comparison of local original paths

A common genuine right germ determines the incoming state of two local
original paths. Position continuity first identifies all positions and
therefore every actual geometric contact. At a participating label, the
same oriented contact triggers actual pair events in both paths. Their
equal outgoing pair limits are reflected back by the actual involution
to recover their incoming phases. At a nonparticipating label, the other
path is also nonparticipating by contact transfer, so velocity continuity
recovers the incoming velocity. No outgoing value is substituted for the
possibly different incoming path value.

The derived actual left affine germs then give left agreement. A bounded
infimum of terminal-agreement intervals remains inside both local source
intervals. Its boundary closes by the preceding incoming-recovery theorem
and extends left by the actual left germ. This proves equality on the
whole closed observation interval from literal terminal-state equality.

No global reverse path, existence certificate, matching, no-simultaneity,
collision-count or strict-incoming premise is used. The right-germ recovery
itself does not require positive diameter; positive diameter is explicit
only for the independently derived left contact-free affine germs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

/-- Actual right-germ agreement determines the literal incoming state of
two local originals at a common interior time. Actual contact reflections
are inverted pairwise, including at disjoint simultaneous contacts. There
is no positive-diameter, matching or global-realization premise. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.eq_at_of_eventuallyEq_right
    {d N : ℕ} {ε a b c e q : ℝ}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (other : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (hq : q ∈ Ioo a b) (hq' : q ∈ Ioo c e)
    (agreement : Γ =ᶠ[𝓝[>] q] Δ) : Γ q = Δ q := by
  have positions (i : Fin N) : (Γ q i).1 = (Δ q i).1 := by
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] q)
      ((original.positionContinuous i q hq).tendsto.mono_left nhdsWithin_le_nhds)
      ((other.positionContinuous i q hq').tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [agreement] with s hs
    exact congrArg (fun z : Boltzmann.Configuration d N => (z i).1) hs
  funext i
  by_cases participates : RealTimeOriginalParticleCollisionAt ε Γ i q
  · obtain ⟨j, ω, actual⟩ := participates
    have contact' : ContactAtNormal ε (Δ q i).1 (Δ q j).1 ω := by
      rw [← positions i, ← positions j]
      exact actual.contact
    have actual' := other.contact_is_collision hq' actual.distinct contact'
    have pairAgreement : (fun s => (Γ s i, Γ s j)) =ᶠ[𝓝[>] q]
        fun s => (Δ s i, Δ s j) := by
      filter_upwards [agreement] with s hs
      rw [hs]
    have reflected : phaseCollisionMap (Γ q i) (Γ q j) ω =
        phaseCollisionMap (Δ q i) (Δ q j) ω :=
      tendsto_nhds_unique_of_eventuallyEq actual.outgoing actual'.outgoing pairAgreement
    have incoming : (Γ q i, Γ q j) = (Δ q i, Δ q j) := by
      calc
        (Γ q i, Γ q j) = phaseCollisionMap
            (phaseCollisionMap (Γ q i) (Γ q j) ω).1
            (phaseCollisionMap (Γ q i) (Γ q j) ω).2 ω :=
          (phaseCollisionMap_twice _ _ _ actual.contact.2).symm
        _ = phaseCollisionMap
            (phaseCollisionMap (Δ q i) (Δ q j) ω).1
            (phaseCollisionMap (Δ q i) (Δ q j) ω).2 ω := by rw [reflected]
        _ = (Δ q i, Δ q j) := phaseCollisionMap_twice _ _ _ actual.contact.2
    exact congrArg Prod.fst incoming
  · have continuous : ContinuousAt (fun s => (Γ s i).2) q := by
      by_contra discontinuous
      exact participates
        ((original.particleCollision_iff_velocityDiscontinuous i q hq).mpr discontinuous)
    have continuous' : ContinuousAt (fun s => (Δ s i).2) q := by
      by_contra discontinuous
      obtain ⟨j, ω, actual⟩ :=
        (other.particleCollision_iff_velocityDiscontinuous i q hq').mpr discontinuous
      have contact : ContactAtNormal ε (Γ q i).1 (Γ q j).1 ω := by
        rw [positions i, positions j]
        exact actual.contact
      exact participates ⟨j, ω, original.contact_is_collision hq actual.distinct contact⟩
    apply Prod.ext (positions i)
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] q)
      (continuous.tendsto.mono_left nhdsWithin_le_nhds)
      (continuous'.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [agreement] with s hs
    exact congrArg (fun z : Boltzmann.Configuration d N => (z i).2) hs

/-- Actual equality on a positive open right interval recovers the
incoming endpoint, not merely a common outgoing limit. Only its right
germ is used, so no global trajectory or realization beyond the local
source intervals is required. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.eq_at_of_eqOn_Ioo_right
    {d N : ℕ} {ε a b c e q r : ℝ}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (other : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (hq : q ∈ Ioo a b) (hq' : q ∈ Ioo c e) (hqr : q < r)
    (agreement : EqOn Γ Δ (Ioo q r)) : Γ q = Δ q := by
  apply original.eq_at_of_eventuallyEq_right other hq hq'
  filter_upwards [Ioo_mem_nhdsGT hqr] with s hs
  exact agreement hs

/-- Equal actual incoming states determine a closed left interval of
agreement, lying strictly inside both source intervals. The left affine
germs, including their genuine free left endpoints, are derived from the
source laws rather than supplied as a reverse-realization certificate. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_agreement_left_interval
    {d N : ℕ} {ε a b c e q : ℝ}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (other : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (hε : 0 < ε) (hq : q ∈ Ioo a b) (hq' : q ∈ Ioo c e)
    (state : Γ q = Δ q) :
    ∃ r : ℝ, a < r ∧ c < r ∧ r < q ∧ ∀ s ∈ Icc r q, Γ s = Δ s := by
  obtain ⟨r, har, hrq, _noContact, affine⟩ :=
    original.exists_left_affine_interval hε hq
  obtain ⟨r', hcr', hr'q, _noContact', affine'⟩ :=
    other.exists_left_affine_interval hε hq'
  refine ⟨max r r', har.trans_le (le_max_left r r'),
    hcr'.trans_le (le_max_right r r'), max_lt hrq hr'q, ?_⟩
  intro s hs
  rw [affine s ⟨(le_max_left r r').trans hs.1, hs.2⟩,
    affine' s ⟨(le_max_right r r').trans hs.1, hs.2⟩, state]

/-- Backward uniqueness on a closed real interval lying inside both
local source intervals, from equality of the literal incoming terminal
state. The bounded terminal-prefix infimum closes by genuine collision
involution and extends by derived left affine germs. This is comparison,
not existence of a reversed or globally extended trajectory. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.eqOn_Icc_of_terminal_eq
    {d N : ℕ} {ε a b c e t T : ℝ}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (other : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo c e)
    (hT : T ∈ Ioo a b) (hT' : T ∈ Ioo c e) (_htT : t ≤ T)
    (state : Γ T = Δ T) : EqOn Γ Δ (Icc t T) := by
  intro u hu
  by_contra different
  have huInside : u ∈ Ioo a b :=
    ⟨ht.1.trans_le hu.1, hu.2.trans_lt hT.2⟩
  have huInside' : u ∈ Ioo c e :=
    ⟨ht'.1.trans_le hu.1, hu.2.trans_lt hT'.2⟩
  let S : Set ℝ := {r | r ∈ Icc u T ∧ EqOn Γ Δ (Icc r T)}
  have terminal : T ∈ S := by
    refine ⟨⟨hu.2, le_rfl⟩, ?_⟩
    intro s hs
    have equal : s = T := le_antisymm hs.2 hs.1
    simpa only [equal] using state
  have nonempty : S.Nonempty := ⟨T, terminal⟩
  have bounded : BddBelow S := ⟨u, fun r hr => hr.1.1⟩
  let q : ℝ := sInf S
  have huq : u ≤ q := le_csInf nonempty (fun r hr => hr.1.1)
  have hqT : q ≤ T := csInf_le bounded terminal
  have hq : q ∈ Ioo a b :=
    ⟨huInside.1.trans_le huq, hqT.trans_lt hT.2⟩
  have hq' : q ∈ Ioo c e :=
    ⟨huInside'.1.trans_le huq, hqT.trans_lt hT'.2⟩
  have after : ∀ s ∈ Ioc q T, Γ s = Δ s := by
    intro s hs
    obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt nonempty hs.1
    exact hr.2 ⟨hrs.le, hs.2⟩
  have boundary : Γ q = Δ q := by
    rcases lt_or_eq_of_le hqT with before | equal
    · exact original.eq_at_of_eqOn_Ioo_right other hq hq' before
        (fun s hs => after s ⟨hs.1, hs.2.le⟩)
    · simpa only [equal] using state
  have huqStrict : u < q := lt_of_le_of_ne huq (by
    intro equal
    exact different (by simpa only [← equal] using boundary))
  obtain ⟨r, _har, _hcr, hrq, agreement⟩ :=
    original.exists_agreement_left_interval other hε hq hq' boundary
  have extensionBound : max r u < q := max_lt hrq huqStrict
  have member : max r u ∈ S := by
    refine ⟨⟨le_max_right r u, extensionBound.le.trans hqT⟩, ?_⟩
    intro s hs
    rcases lt_trichotomy s q with earlier | rfl | later
    · exact agreement s ⟨(le_max_left r u).trans hs.1, earlier.le⟩
    · exact boundary
    · exact after s ⟨later, hs.2⟩
  exact (not_le_of_gt extensionBound) (csInf_le bounded member)

end Boltzmann.HardSphere
