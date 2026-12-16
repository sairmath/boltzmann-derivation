module

public import Boltzmann.HardSphere.BFKRawCollisionBound
public import Boltzmann.HardSphere.OrdinaryLocus

/-!
# BFK for the original Definition 1.1 trajectory semantics

Original collision events have no incoming-sign field. The sign is proved
here from nonoverlap on a genuine outgoing affine interval and the velocity
reflection law. No-simultaneity then yields the exactly-two clause required
by Definition 3.7. Finite original horizons remain explicit regularity data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal Topology InnerProductSpace

private theorem inner_nonneg_of_outgoing_nonoverlap {d : ℕ}
    (ω w : Boltzmann.Velocity d) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hω : ‖ω‖ = 1)
    (h : ∀ s : ℝ, 0 < s → s < L → ε ≤ ‖ε • ω + s • w‖) :
    0 ≤ ⟪w, ω⟫_ℝ := by
  by_contra hnot
  have hc : ⟪w, ω⟫_ℝ < 0 := lt_of_not_ge hnot
  let s : ℝ := min (L / 2) ((-ε * ⟪w, ω⟫_ℝ) / (‖w‖ ^ 2 + 1))
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hs : 0 < s := lt_min (half_pos hL) (div_pos (by nlinarith) hden)
  have hsL : s < L := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : s * (‖w‖ ^ 2 + 1) ≤ -ε * ⟪w, ω⟫_ℝ :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hsmall' := mul_le_mul_of_nonneg_left hsmall hs.le
  have hnorm := sq_le_sq₀ hε.le (norm_nonneg (ε • ω + s • w)) |>.mpr (h s hs hsL)
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, hω, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_comm ω w] at hnorm
  have hneg : ε * s * ⟪w, ω⟫_ℝ < 0 := mul_neg_of_pos_of_neg (mul_pos hε hs) hc
  nlinarith

private theorem original_freeFlight_left_data {d N : ℕ} {γ : RawTrajectory d N}
    (i : Fin N) (hcontinuous : Continuous (trajectoryPosition γ i))
    {a b : ℝ≥0} (hab : a < b) (hflight : ParticleFreeFlightOn γ i (Set.Ioo a b)) :
    ∃ v : Boltzmann.Velocity d,
      (∀ t ∈ Set.Ioo a b, trajectoryPosition γ i t = trajectoryPosition γ i a +
        ((t : ℝ) - a) • v) ∧ HasOutgoingVelocityAt γ i a v := by
  obtain ⟨x₀, v, hx, hv⟩ := hflight
  have hclosed := hx.closure hcontinuous
    (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
  have ha : trajectoryPosition γ i a = x₀ + (a : ℝ) • v :=
    hclosed (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩)
  refine ⟨v, ?_, ?_⟩
  · intro t ht
    rw [hx ht, ha]
    module
  · have heq : trajectoryVelocity γ i =ᶠ[𝓝[Set.Ioo a b] a] fun _ => v :=
      Filter.eventually_of_mem self_mem_nhdsWithin hv
    have ht : Tendsto (trajectoryVelocity γ i) (𝓝[Set.Ioo a b] a) (𝓝 v) :=
      tendsto_const_nhds.congr' heq.symm
    simpa only [HasOutgoingVelocityAt, nhdsWithin_Ioo_eq_nhdsGT hab] using ht

/-- Nonoverlap after an original collision forces its incoming coefficient
to be nonpositive. The proof uses a genuine following free-flight interval;
the sign is not inserted into `OriginalCollisionAtPair`. -/
theorem OriginalHardSphereTrajectory.incoming_nonpos_of_right_gap
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (hγ : OriginalHardSphereTrajectory ε z₀ γ) (hε : 0 < ε)
    {a b : ℝ≥0} (hgap : OriginalCollisionFreeInterval ε γ a b)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (hc : OriginalCollisionAtPair ε γ a i j ω) :
    collisionCoefficient (trajectoryVelocity γ i a) (trajectoryVelocity γ j a) ω ≤ 0 := by
  obtain ⟨vi, hxi, hvi⟩ := original_freeFlight_left_data i (hγ.positionContinuous i)
    hgap.1 (hγ.intervalFreeFlight i (hgap.particle i))
  obtain ⟨vj, hxj, hvj⟩ := original_freeFlight_left_data j (hγ.positionContinuous j)
    hgap.1 (hγ.intervalFreeFlight j (hgap.particle j))
  have hviEq : vi = postVelocity (trajectoryVelocity γ i a) (trajectoryVelocity γ j a) ω := by
    simpa only [trajectoryVelocity] using tendsto_nhds_unique hvi hc.hasOutgoingVelocity_first
  have hvjEq : vj = postPartnerVelocity (trajectoryVelocity γ i a) (trajectoryVelocity γ j a) ω := by
    have he := tendsto_nhds_unique hvj hc.swap.hasOutgoingVelocity_first
    simpa only [postVelocity_swap_neg, trajectoryVelocity] using he
  have hnonoverlap : ∀ s : ℝ, 0 < s → s < (b : ℝ) - a →
      ε ≤ ‖ε • ω + s • (vi - vj)‖ := by
    intro s hs hsL
    let t : ℝ≥0 := NNReal.mk ((a : ℝ) + s) (by positivity)
    have ht : t ∈ Set.Ioo a b := by
      constructor
      · change (a : ℝ) < (a : ℝ) + s
        linarith
      · change (a : ℝ) + s < (b : ℝ)
        linarith
    have hpos : trajectoryPosition γ i t - trajectoryPosition γ j t =
        ε • ω + s • (vi - vj) := by
      rw [hxi t ht, hxj t ht]
      have htime : (t : ℝ) - a = s := by simp [t]
      rw [htime, ← hc.contact.1]
      change trajectoryPosition γ i a + s • vi - (trajectoryPosition γ j a + s • vj) =
        (trajectoryPosition γ i a - trajectoryPosition γ j a) + s • (vi - vj)
      module
    have hn := hγ.remainsNonoverlapping t i j hc.distinct
    rw [dist_eq_norm] at hn
    change ε ≤ ‖trajectoryPosition γ i t - trajectoryPosition γ j t‖ at hn
    simpa only [hpos] using hn
  have hsign := inner_nonneg_of_outgoing_nonoverlap ω (vi - vj) hε
    (sub_pos.mpr (by exact_mod_cast hgap.1)) hc.contact.2 hnonoverlap
  change 0 ≤ collisionCoefficient vi vj ω at hsign
  rw [hviEq, hvjEq, collisionCoefficient_post _ _ _ hc.contact.2] at hsign
  linarith

private theorem right_gap_of_finite_initial_sections (S : Set ℝ≥0)
    (hfinite : ∀ T : ℝ≥0, (S ∩ Set.Iic T).Finite) (a : ℝ≥0) :
    ∃ b : ℝ≥0, a < b ∧ Disjoint (Set.Ioo a b) S := by
  classical
  let s := (hfinite (a + 1)).toFinset.filter (fun t => a < t)
  have hs (t : ℝ≥0) : t ∈ s ↔ t ∈ S ∧ t ≤ a + 1 ∧ a < t := by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic]
    tauto
  by_cases hn : s.Nonempty
  · let b := s.min' hn
    have hb := (hs b).mp (s.min'_mem hn)
    refine ⟨b, hb.2.2, Set.disjoint_left.mpr ?_⟩
    intro t ht htS
    have hts : t ∈ s := (hs t).mpr ⟨htS, ht.2.le.trans hb.2.1, ht.1⟩
    exact (not_le_of_gt ht.2) (s.min'_le t hts)
  · refine ⟨a + 1, by simp, Set.disjoint_left.mpr ?_⟩
    intro t ht htS
    exact hn ⟨t, (hs t).mpr ⟨htS, ht.2.le, ht.1⟩⟩

private theorem isDiscrete_of_finite_initial_sections (S : Set ℝ≥0)
    (hfinite : ∀ T : ℝ≥0, (S ∩ Set.Iic T).Finite) : IsDiscrete S := by
  apply IsDiscrete.of_nhdsWithin
  intro t ht
  have hT : t < t + 1 := by simp
  calc
    𝓝[S] t = 𝓝[S ∩ Set.Iio (t + 1)] t :=
      (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT))).symm
    _ ≤ 𝓝[S ∩ Set.Iic (t + 1)] t :=
      nhdsWithin_mono _ (show S ∩ Set.Iio (t + 1) ⊆ S ∩ Set.Iic (t + 1) from
        fun _ h => ⟨h.1, Set.Iio_subset_Iic_self h.2⟩)
    _ = pure t := (hfinite (t + 1)).isDiscrete.nhdsWithin t ⟨ht, hT.le⟩

/-- Original trajectories with no simultaneous collisions and finite
original collision sets on finite horizons satisfy Definition 3.7 exactly.
The incoming sign is derived from nonoverlap, not assumed. -/
theorem OriginalHardSphereTrajectory.admissible_of_regular
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (hγ : OriginalHardSphereTrajectory ε z₀ γ) (hε : 0 < ε)
    (hNoSimultaneous : NoSimultaneousCollisions ε γ)
    (hfinite : ∀ T : ℝ≥0, (originalCollisionTimes ε γ ∩ Set.Iic T).Finite) :
    AdmissibleTrajectory ε γ := by
  have hd := isDiscrete_of_finite_initial_sections (originalCollisionTimes ε γ) hfinite
  refine {
    piecewiseAffine := ?_
    positionContinuous := hγ.positionContinuous
    velocityLeftContinuous := hγ.velocityLeftContinuous
    discontinuityTimesDiscrete := by simpa only [hγ.originalCollisionTimes_eq] using hd
    collisionLaw := ?_ }
  · intro i
    refine ⟨originalCollisionTimes ε γ, hd, ?_⟩
    intro a b hab hdisjoint
    exact hγ.intervalFreeFlight i (OriginalCollisionFreeInterval.particle ⟨hab, hdisjoint⟩ i)
  · intro t ht
    rw [← hγ.originalCollisionTimes_eq] at ht
    obtain ⟨i, j, ω, hc⟩ := ht
    obtain ⟨b, htb, hdisjoint⟩ := right_gap_of_finite_initial_sections _ hfinite t
    refine ⟨i, j, ω, {
      precollisional := ⟨hc.distinct, hc.contact,
        hγ.incoming_nonpos_of_right_gap hε ⟨htb, hdisjoint⟩ hc⟩
      discontinuities := {
        distinct := hc.distinct
        first := hc.firstDiscontinuous
        second := hc.secondDiscontinuous
        only := ?_ }
      outgoing := hc.outgoing }⟩
    intro k
    constructor
    · intro hk
      obtain ⟨l, ν, hkl⟩ := (hγ.particleCollision_iff_velocityDiscontinuous k t).2 hk
      rcases hNoSimultaneous hc hkl with hsame | hswap
      · exact Or.inl hsame.1.symm
      · exact Or.inr hswap.2.symm
    · rintro (rfl | rfl)
      · exact hc.firstDiscontinuous
      · exact hc.secondDiscontinuous

/-- The exact quoted numerical BFK bound for the original, signless
Definition 1.1 collision carrier, under the explicit regularity inputs. -/
theorem OriginalHardSphereTrajectory.originalGlobalCollisionBound_bFK
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (hγ : OriginalHardSphereTrajectory ε z₀ γ) (hε : 0 < ε)
    (hNoSimultaneous : NoSimultaneousCollisions ε γ)
    (hfinite : ∀ T : ℝ≥0, (originalCollisionTimes ε γ ∩ Set.Iic T).Finite) :
    OriginalGlobalCollisionBound ε γ (bFKCollisionBound N) := by
  have ha := hγ.admissible_of_regular hε hNoSimultaneous hfinite
  have hf : FreeFlightTrajectory ε γ := by
    intro i a b hab
    apply hγ.intervalFreeFlight i
    refine ⟨hab.1, hab.2.mono_right ?_⟩
    intro t ht
    exact (ha.particleCollisionAt_iff_originalParticleCollisionAt i t).2 ht
  have htimes : collisionTimes ε γ = originalCollisionTimes ε γ :=
    ha.collisionTimes_eq.trans hγ.originalCollisionTimes_eq.symm
  have hr : ∀ T : ℝ≥0, RegularTrajectoryOn ε γ T := by
    intro T
    exact ⟨ha, by simpa only [collisionTimesUpTo, htimes] using hfinite T⟩
  have hb := satisfiesBFKCollisionBound_of_freeFlight_regular hε hf hr
  exact ⟨by simpa only [htimes] using hb.collisionTimesFinite,
    by simpa only [htimes] using hb.collisionCount_le⟩

end Boltzmann.HardSphere
