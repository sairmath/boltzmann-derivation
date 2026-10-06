module

public import Boltzmann.HardSphere.AlexanderOriginalReversePrefix
public import Boltzmann.Kinetic.FreeTransport

/-!
# Finite reverse comparison of two actual original trajectories

Both paths here genuinely satisfy the literal original laws. Their common
initial state is the outgoing-corrected reversal of the observed state of
the other path. A local comparison identifies actual outgoing states by
the ordered-pair reflection law and compares the resulting affine germs.
An agreed-prefix supremum then extends equality to the finite horizon.
No reverse trajectory is presumed to exist merely because a forward path
exists; the separately supplied actual paths remain explicit inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

private theorem reverse_comparison_outgoing_eq
    {d N : ℕ} {ε : ℝ} {X Z : Boltzmann.Configuration d N}
    {σ ρ : RawTrajectory d N}
    (forward : OriginalHardSphereTrajectory ε X σ)
    (backward : OriginalHardSphereTrajectory ε Z ρ) (a r : ℝ≥0)
    (state : σ a = reverseConfigurationVelocities (backward.outgoingConfiguration r)) :
    forward.outgoingConfiguration a = reverseConfigurationVelocities (ρ r) := by
  have positions (i : Fin N) : (σ a i).1 = (ρ r i).1 := by
    rw [state]
    exact backward.outgoingConfiguration_position r i
  funext i
  by_cases collision : OriginalParticleCollisionAt ε σ i a
  · obtain ⟨j, ω, actual⟩ := collision
    have contact : ContactAtNormal ε (Boltzmann.position (ρ r i))
        (Boltzmann.position (ρ r j)) ω := by
      change ContactAtNormal ε (ρ r i).1 (ρ r j).1 ω
      rw [← positions i, ← positions j]
      exact actual.contact
    have actual' := backward.contact_is_collision actual.distinct contact
    have pairs : (forward.outgoingConfiguration a i, forward.outgoingConfiguration a j) =
        (reverseConfigurationVelocities (ρ r) i, reverseConfigurationVelocities (ρ r) j) := by
      calc
        _ = phaseCollisionMap (σ a i) (σ a j) ω := forward.outgoingConfiguration_pair actual
        _ = phaseCollisionMap
            (reverseConfigurationVelocities (backward.outgoingConfiguration r) i)
            (reverseConfigurationVelocities (backward.outgoingConfiguration r) j) ω := by rw [state]
        _ = _ := backward.reversedOutgoingConfiguration_pair_reflection actual'
    exact congrArg Prod.fst pairs
  · have noBackward : ¬ OriginalParticleCollisionAt ε ρ i r := by
      rintro ⟨j, ω, actual⟩
      have contact : ContactAtNormal ε (Boltzmann.position (σ a i))
          (Boltzmann.position (σ a j)) ω := by
        change ContactAtNormal ε (σ a i).1 (σ a j).1 ω
        rw [positions i, positions j]
        exact actual.contact
      exact collision ⟨j, ω, forward.contact_is_collision actual.distinct contact⟩
    rw [forward.outgoingConfiguration_apply_eq_of_not_particleCollision a i collision, state]
    change ((backward.outgoingConfiguration r i).1, -(backward.outgoingConfiguration r i).2) = _
    rw [backward.outgoingConfiguration_apply_eq_of_not_particleCollision r i noBackward]
    rfl

private theorem reverse_comparison_right_affine
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0) :
    ∃ b : ℝ≥0, a < b ∧ ∀ t ∈ Ioo a b, ∀ i : Fin N,
      γ t i = Boltzmann.Kinetic.freeTransport ((t : ℝ) - a)
        (original.outgoingConfiguration a i) := by
  obtain ⟨b, hab, noContact⟩ := original.exists_contactFree_right_interval hε a
  have gap : OriginalCollisionFreeInterval ε γ a b := by
    refine ⟨hab, Set.disjoint_left.mpr ?_⟩
    rintro t ht ⟨i, j, ω, collision⟩
    exact noContact t ⟨ht.1, ht.2.le⟩ i j (contactAtNormal_dist hε.le collision.contact)
  refine ⟨b, hab, ?_⟩
  intro t ht i
  obtain ⟨x₀, v, hx, hv⟩ := original.intervalFreeFlight i (gap.particle i)
  have hxclosed : ∀ s ∈ Icc a b, trajectoryPosition γ i s = x₀ + (s : ℝ) • v := by
    have he := hx.closure (original.positionContinuous i)
      (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
    rwa [closure_Ioo hab.ne] at he
  have event : trajectoryVelocity γ i =ᶠ[𝓝[>] a] fun _ => v :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) hv
  have limit : Tendsto (trajectoryVelocity γ i) (𝓝[>] a) (𝓝 v) :=
    tendsto_const_nhds.congr' event.symm
  have outgoing : Tendsto (trajectoryVelocity γ i) (𝓝[>] a)
      (𝓝 (original.outgoingConfiguration a i).2) :=
    continuous_snd.continuousAt.tendsto.comp
      ((original.tendsto_outgoingConfiguration a).apply_nhds i)
  have velocityAt : (original.outgoingConfiguration a i).2 = v :=
    tendsto_nhds_unique outgoing limit
  apply Prod.ext
  · change trajectoryPosition γ i t = (original.outgoingConfiguration a i).1 +
      ((t : ℝ) - a) • (original.outgoingConfiguration a i).2
    rw [original.outgoingConfiguration_position a i, velocityAt]
    change trajectoryPosition γ i t = trajectoryPosition γ i a + ((t : ℝ) - a) • v
    rw [hxclosed t ⟨ht.1.le, ht.2.le⟩, hxclosed a ⟨le_rfl, hab.le⟩]
    module
  · change trajectoryVelocity γ i t = (original.outgoingConfiguration a i).2
    exact (hv ht).trans velocityAt.symm

private theorem reverse_comparison_left_affine
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a : ℝ≥0} (ha : 0 < a) :
    ∃ b : ℝ≥0, b < a ∧ ∀ t ∈ Ioo b a, ∀ i : Fin N,
      original.outgoingConfiguration t i =
        Boltzmann.Kinetic.freeTransport ((t : ℝ) - a) (γ a i) := by
  obtain ⟨b, hba, noContact⟩ := original.exists_contactFree_left_interval hε ha
  have gap : OriginalCollisionFreeInterval ε γ b a := by
    refine ⟨hba, Set.disjoint_left.mpr ?_⟩
    rintro t ht ⟨i, j, ω, collision⟩
    exact noContact t ht i j (contactAtNormal_dist hε.le collision.contact)
  refine ⟨b, hba, ?_⟩
  intro t ht i
  rw [original.outgoingConfiguration_eq_of_noContact hε.le t (fun j k _ => noContact t ht j k)]
  obtain ⟨x₀, v, hx, hv⟩ := original.intervalFreeFlight i (gap.particle i)
  have hxclosed : ∀ s ∈ Icc b a, trajectoryPosition γ i s = x₀ + (s : ℝ) • v := by
    have he := hx.closure (original.positionContinuous i)
      (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
    rwa [closure_Ioo hba.ne] at he
  letI : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨b, hba⟩
  have incoming : Tendsto (trajectoryVelocity γ i) (𝓝[<] a)
      (𝓝 (trajectoryVelocity γ i a)) :=
    (original.velocityLeftContinuous i a).mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)
  have event : trajectoryVelocity γ i =ᶠ[𝓝[<] a] fun _ => v :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hba) hv
  have constant : Tendsto (trajectoryVelocity γ i) (𝓝[<] a) (𝓝 v) :=
    tendsto_const_nhds.congr' event.symm
  have velocityAt : v = trajectoryVelocity γ i a := tendsto_nhds_unique constant incoming
  apply Prod.ext
  · change trajectoryPosition γ i t = trajectoryPosition γ i a +
      ((t : ℝ) - a) • trajectoryVelocity γ i a
    rw [← velocityAt, hxclosed t ⟨ht.1.le, ht.2.le⟩, hxclosed a ⟨hba.le, le_rfl⟩]
    module
  · change trajectoryVelocity γ i t = trajectoryVelocity γ i a
    exact (hv ht).trans velocityAt

private theorem reverse_comparison_freeTransport
    {d : ℕ} (s : ℝ) (z : Boltzmann.PhasePoint d) :
    ((Boltzmann.Kinetic.freeTransport s z).1, -(Boltzmann.Kinetic.freeTransport s z).2) =
      Boltzmann.Kinetic.freeTransport (-s) (z.1, -z.2) := by
  apply Prod.ext
  · simp only [Boltzmann.Kinetic.freeTransport]
    module
  · rfl

/-- Two actual original trajectories at the same outgoing-corrected
reverse state agree on a positive closed right interval inside the finite
horizon. Collision states are included; the outgoing pair is recovered by
the genuine involutive source reflection rather than assumed equal. -/
theorem OriginalHardSphereTrajectory.exists_reverseAgreement_right_interval
    {d N : ℕ} {ε : ℝ} {X Z : Boltzmann.Configuration d N} {σ ρ : RawTrajectory d N}
    (forward : OriginalHardSphereTrajectory ε X σ)
    (backward : OriginalHardSphereTrajectory ε Z ρ) (hε : 0 < ε)
    (T a : ℝ≥0) (ha : a < T) (state : σ a = backward.reversePrefix T a) :
    ∃ c : ℝ≥0, a < c ∧ c ≤ T ∧ ∀ t ∈ Icc a c, σ t = backward.reversePrefix T t := by
  obtain ⟨b, hab, affine⟩ := reverse_comparison_right_affine forward hε a
  obtain ⟨B, hBr, affine'⟩ := reverse_comparison_left_affine backward hε
    (tsub_pos_iff_lt.mpr ha)
  have hBT : B ≤ T := hBr.le.trans tsub_le_self
  have haTB : a < T - B := (lt_tsub_iff_left_of_le hBT).mpr
    ((lt_tsub_iff_right_of_le ha.le).mp hBr)
  obtain ⟨c, hac, hc⟩ := exists_between (lt_min hab haTB)
  have hcb : c < b := hc.trans_le (min_le_left _ _)
  have hcTB : c < T - B := hc.trans_le (min_le_right _ _)
  have hcT : c < T := hcTB.trans_le tsub_le_self
  have hBtc : B < T - c := (lt_tsub_iff_left_of_le hcT.le).mpr
    ((lt_tsub_iff_right_of_le hBT).mp hcTB)
  have outgoing : forward.outgoingConfiguration a = reverseConfigurationVelocities (ρ (T - a)) :=
    reverse_comparison_outgoing_eq forward backward a (T - a) state
  refine ⟨c, hac, hcT.le, ?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with equal | hat
  · simpa only [← equal] using state
  · have htT : t ≤ T := ht.2.trans hcT.le
    have hBt : B < T - t := hBtc.trans_le (tsub_le_tsub_left ht.2 T)
    have htr : T - t < T - a := tsub_lt_tsub_left_of_le htT hat
    have timeDifference : -(((T - t : ℝ≥0) : ℝ) - ((T - a : ℝ≥0) : ℝ)) = (t : ℝ) - a := by
      rw [NNReal.coe_sub htT, NNReal.coe_sub ha.le]
      ring
    funext i
    rw [affine t ⟨hat, ht.2.trans_lt hcb⟩ i, outgoing]
    change _ = ((backward.outgoingConfiguration (T - t) i).1,
      -(backward.outgoingConfiguration (T - t) i).2)
    rw [affine' (T - t) ⟨hBt, htr⟩ i, reverse_comparison_freeTransport, timeDifference]
    rfl

/-- Exact finite reverse comparison of two genuine original trajectories.
The corrected initial equality is explicit, and the observation horizon
may itself be a collision. Neither actual trajectory is replaced by an
assumed certified backward path. -/
theorem OriginalHardSphereTrajectory.eq_reversePrefix_of_initial_eq
    {d N : ℕ} {ε : ℝ} {X Z : Boltzmann.Configuration d N} {σ ρ : RawTrajectory d N}
    (forward : OriginalHardSphereTrajectory ε X σ)
    (backward : OriginalHardSphereTrajectory ε Z ρ) (hε : 0 < ε)
    (T : ℝ≥0) (initial : σ 0 = backward.reversePrefix T 0) :
    ∀ t ∈ Icc (0 : ℝ≥0) T, σ t = backward.reversePrefix T t := by
  let S : Set ℝ≥0 := {a | a ≤ T ∧ ∀ t : ℝ≥0, t ≤ a → σ t = backward.reversePrefix T t}
  have zero : (0 : ℝ≥0) ∈ S := by
    refine ⟨zero_le, ?_⟩
    intro t ht
    have equal : t = 0 := le_antisymm ht zero_le
    simpa only [equal] using initial
  have nonempty : S.Nonempty := ⟨0, zero⟩
  have bounded : BddAbove S := ⟨T, fun _ ht => ht.1⟩
  let a : ℝ≥0 := sSup S
  have atMost : a ≤ T := csSup_le nonempty (fun _ ht => ht.1)
  have before : ∀ t : ℝ≥0, t < a → σ t = backward.reversePrefix T t := by
    intro t ht
    obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup nonempty ht
    exact hb.2 t htb.le
  have boundary : σ a = backward.reversePrefix T a := by
    by_cases ha0 : a = 0
    · simpa only [ha0] using initial
    · have positive : 0 < a := pos_iff_ne_zero.mpr ha0
      letI : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, positive⟩
      apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[<] a)
        ((forward.configurationLeftContinuous a).mono_left
          (nhdsWithin_mono _ Iio_subset_Iic_self))
        ((backward.reversePrefix_configurationLeftContinuous hε T a).mono_left
          (nhdsWithin_mono _ Iio_subset_Iic_self))
      exact Filter.eventually_of_mem self_mem_nhdsWithin before
  have endpoint : a = T := by
    apply le_antisymm atMost
    by_contra not_le
    have haT : a < T := lt_of_not_ge not_le
    obtain ⟨c, hac, hcT, agreement⟩ :=
      forward.exists_reverseAgreement_right_interval backward hε T a haT boundary
    have member : c ∈ S := by
      refine ⟨hcT, ?_⟩
      intro t ht
      rcases lt_trichotomy t a with hta | rfl | hat
      · exact before t hta
      · exact boundary
      · exact agreement t ⟨hat.le, ht⟩
    exact (not_le_of_gt hac) (le_csSup bounded member)
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact before t (by simpa only [endpoint] using hlt)
  · simpa only [endpoint] using boundary

/-- If both actual source paths exist and the original and observation
states are contact-free, reversing the observed incoming configuration
provides the genuine initial state of a path that returns to Y at the
finite horizon. The two actual existence certificates are inputs here;
their almost-everywhere availability is a separate null-pullback theorem. -/
theorem OriginalHardSphereTrajectory.eq_at_horizon_of_reversed_initial
    {d N : ℕ} {ε : ℝ} {Y : Boltzmann.Configuration d N} {σ ρ : RawTrajectory d N}
    (T : ℝ≥0)
    (forward : OriginalHardSphereTrajectory ε (reverseConfigurationVelocities (ρ T)) σ)
    (backward : OriginalHardSphereTrajectory ε (reverseConfigurationVelocities Y) ρ)
    (hε : 0 < ε)
    (noInitialContact : ∀ i j : Fin N, i ≠ j → dist (Y i).1 (Y j).1 ≠ ε)
    (noTerminalContact : ∀ i j : Fin N, i ≠ j → dist (ρ T i).1 (ρ T j).1 ≠ ε) :
    σ T = Y := by
  have terminalOutgoing : backward.outgoingConfiguration T = ρ T :=
    backward.outgoingConfiguration_eq_of_noContact hε.le T noTerminalContact
  have initialOutgoing : backward.outgoingConfiguration 0 = ρ 0 := by
    apply backward.outgoingConfiguration_eq_of_noContact hε.le 0
    intro i j distinct
    simpa only [backward.initial, reverseConfigurationVelocities] using
      noInitialContact i j distinct
  have start : σ 0 = backward.reversePrefix T 0 := by
    rw [backward.reversePrefix_zero T, terminalOutgoing]
    exact forward.initial
  have equality := forward.eq_reversePrefix_of_initial_eq backward hε T start T ⟨zero_le, le_rfl⟩
  rw [backward.reversePrefix_horizon T, initialOutgoing, backward.initial] at equality
  simpa only [reverseConfigurationVelocities_involutive d N Y] using equality

end Boltzmann.HardSphere
