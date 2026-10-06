module

public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalAffine

/-!
# Forward uniqueness among literal local original trajectories

Two actual local original paths at the same incoming phase state have
the same genuine outgoing velocities. An actual oriented contact in
either path transfers through that common state to an actual event in
the other path. A nonparticipating label has continuous velocity in both
paths, because any event in the second path would transfer back to the
first. Thus the derived right affine germs agree without assuming a
matching, no-simultaneity, strict incoming sign or a free initial state.

On a compact forward interval strictly inside both source intervals,
incoming position/velocity left limits close an agreed prefix. Its
supremum is still inside both source intervals, where the actual right
agreement extends it. This proves equality on the entire closed forward
interval, including a possible incoming collision value at its right
endpoint. No global extension or finite collision count is involved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

private theorem local_outgoing_velocity_eq_of_state_eq
    {d N : ℕ} {ε a b c e t : ℝ}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (other : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo c e)
    (state : Γ t = Δ t) (i : Fin N) (v w : Boltzmann.Velocity d)
    (outgoing : Tendsto (fun s => (Γ s i).2) (𝓝[>] t) (𝓝 v))
    (outgoing' : Tendsto (fun s => (Δ s i).2) (𝓝[>] t) (𝓝 w)) : v = w := by
  by_cases participates : RealTimeOriginalParticleCollisionAt ε Γ i t
  · obtain ⟨j, ω, actual⟩ := participates
    have contact' : ContactAtNormal ε (Δ t i).1 (Δ t j).1 ω := by
      simpa only [state] using actual.contact
    have actual' := other.contact_is_collision ht' actual.distinct contact'
    have first := tendsto_nhds_unique outgoing actual.hasOutgoingVelocity_first
    have second := tendsto_nhds_unique outgoing' actual'.hasOutgoingVelocity_first
    rw [state] at first
    exact first.trans second.symm
  · have continuous : ContinuousAt (fun s => (Γ s i).2) t := by
      by_contra discontinuous
      exact participates
        ((original.particleCollision_iff_velocityDiscontinuous i t ht).mpr discontinuous)
    have continuous' : ContinuousAt (fun s => (Δ s i).2) t := by
      by_contra discontinuous
      obtain ⟨j, ω, actual⟩ :=
        (other.particleCollision_iff_velocityDiscontinuous i t ht').mpr discontinuous
      have contact : ContactAtNormal ε (Γ t i).1 (Γ t j).1 ω := by
        simpa only [state] using actual.contact
      exact participates ⟨j, ω, original.contact_is_collision ht actual.distinct contact⟩
    have first := tendsto_nhds_unique outgoing
      (continuous.tendsto.mono_left nhdsWithin_le_nhds)
    have second := tendsto_nhds_unique outgoing'
      (continuous'.tendsto.mono_left nhdsWithin_le_nhds)
    rw [state] at first
    exact first.trans second.symm

/-- Two literal local original trajectories agreeing at an interior
incoming state agree on a positive closed right interval. The new right
endpoint is strictly inside both source intervals. Their actual right
germs are derived, not supplied as a realization or uniqueness premise. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_agreement_right_interval
    {d N : ℕ} {ε a b c e t : ℝ}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (other : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo c e)
    (state : Γ t = Δ t) :
    ∃ r : ℝ, t < r ∧ r < b ∧ r < e ∧ ∀ s ∈ Icc t r, Γ s = Δ s := by
  obtain ⟨r, V, htr, hrb, outgoing, affine⟩ :=
    original.exists_right_affine_interval hε ht
  obtain ⟨r', W, htr', hr'e, outgoing', affine'⟩ :=
    other.exists_right_affine_interval hε ht'
  have velocities : V = W := by
    funext i
    exact local_outgoing_velocity_eq_of_state_eq original other ht ht' state i (V i) (W i)
      (continuous_snd.continuousAt.tendsto.comp (outgoing.apply_nhds i))
      (continuous_snd.continuousAt.tendsto.comp (outgoing'.apply_nhds i))
  refine ⟨min r r', lt_min htr htr', (min_le_left r r').trans_lt hrb,
    (min_le_right r r').trans_lt hr'e, ?_⟩
  intro s hs
  rcases eq_or_lt_of_le hs.1 with equal | after
  · simpa only [← equal] using state
  · rw [affine s ⟨after, hs.2.trans (min_le_left r r')⟩,
      affine' s ⟨after, hs.2.trans (min_le_right r r')⟩, velocities, state]

private theorem local_eq_at_of_eq_on_Ioo
    {d N : ℕ} {ε a b c e r s : ℝ}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (other : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (hrs : r < s) (hs : s ∈ Ioo a b) (hs' : s ∈ Ioo c e)
    (before : EqOn Γ Δ (Ioo r s)) : Γ s = Δ s := by
  funext i
  have position : Tendsto (fun u => (Γ u i).1) (𝓝[<] s) (𝓝 (Γ s i).1) :=
    (original.positionContinuous i s hs).tendsto.mono_left nhdsWithin_le_nhds
  have velocity : Tendsto (fun u => (Γ u i).2) (𝓝[<] s) (𝓝 (Γ s i).2) :=
    (original.velocityLeftContinuous i s hs).mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)
  have position' : Tendsto (fun u => (Δ u i).1) (𝓝[<] s) (𝓝 (Δ s i).1) :=
    (other.positionContinuous i s hs').tendsto.mono_left nhdsWithin_le_nhds
  have velocity' : Tendsto (fun u => (Δ u i).2) (𝓝[<] s) (𝓝 (Δ s i).2) :=
    (other.velocityLeftContinuous i s hs').mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)
  have agreement : (fun u => Γ u i) =ᶠ[𝓝[<] s] fun u => Δ u i := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrs)] with u beforeRight afterLeft
    exact congrFun (before ⟨afterLeft, beforeRight⟩) i
  exact tendsto_nhds_unique_of_eventuallyEq
    (position.prodMk_nhds velocity) (position'.prodMk_nhds velocity') agreement

/-- Forward uniqueness on every closed real interval lying inside both
local source intervals, from equality of the literal incoming state at
its left endpoint. The degenerate interval is included. Neither path
needs a global extension, a finite event carrier or a uniqueness
certificate, and the right endpoint retains its incoming phase value. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.eqOn_Icc_of_eq
    {d N : ℕ} {ε a b c e t T : ℝ}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (other : OriginalHardSphereTrajectoryOnOpenInterval ε Δ c e)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo c e)
    (hT : T ∈ Ioo a b) (hT' : T ∈ Ioo c e) (_htT : t ≤ T)
    (state : Γ t = Δ t) : EqOn Γ Δ (Icc t T) := by
  intro u hu
  by_contra different
  have huInside : u ∈ Ioo a b :=
    ⟨ht.1.trans_le hu.1, hu.2.trans_lt hT.2⟩
  have huInside' : u ∈ Ioo c e :=
    ⟨ht'.1.trans_le hu.1, hu.2.trans_lt hT'.2⟩
  let S : Set ℝ := {r | r ∈ Icc t u ∧ EqOn Γ Δ (Icc t r)}
  have initial : t ∈ S := by
    refine ⟨⟨le_rfl, hu.1⟩, ?_⟩
    intro s hs
    have equal : s = t := le_antisymm hs.2 hs.1
    simpa only [equal] using state
  have nonempty : S.Nonempty := ⟨t, initial⟩
  have bounded : BddAbove S := ⟨u, fun r hr => hr.1.2⟩
  let q : ℝ := sSup S
  have htq : t ≤ q := le_csSup bounded initial
  have hqu : q ≤ u := csSup_le nonempty (fun r hr => hr.1.2)
  have hq : q ∈ Ioo a b :=
    ⟨ht.1.trans_le htq, hqu.trans_lt huInside.2⟩
  have hq' : q ∈ Ioo c e :=
    ⟨ht'.1.trans_le htq, hqu.trans_lt huInside'.2⟩
  have before : ∀ s ∈ Ico t q, Γ s = Δ s := by
    intro s hs
    obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup nonempty hs.2
    exact hr.2 ⟨hs.1, hsr.le⟩
  have boundary : Γ q = Δ q := by
    rcases eq_or_lt_of_le htq with equal | after
    · simpa only [← equal] using state
    · exact local_eq_at_of_eq_on_Ioo original other after hq hq'
        (fun s hs => before s ⟨hs.1.le, hs.2⟩)
  have hquStrict : q < u := lt_of_le_of_ne hqu (by
    intro equal
    exact different (by simpa only [equal] using boundary))
  obtain ⟨r, hqr, _hrb, _hre, agreement⟩ :=
    original.exists_agreement_right_interval other hε hq hq' boundary
  have extensionBound : q < min r u := lt_min hqr hquStrict
  have member : min r u ∈ S := by
    refine ⟨⟨htq.trans extensionBound.le, min_le_right r u⟩, ?_⟩
    intro s hs
    rcases lt_trichotomy s q with earlier | rfl | later
    · exact before s ⟨hs.1, earlier⟩
    · exact boundary
    · exact agreement s ⟨later.le, hs.2.trans (min_le_left r u)⟩
  exact (not_le_of_gt extensionBound) (le_csSup bounded member)

end Boltzmann.HardSphere
