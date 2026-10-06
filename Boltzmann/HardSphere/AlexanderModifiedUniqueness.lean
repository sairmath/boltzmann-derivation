module

public import Boltzmann.HardSphere.AlexanderModifiedCollisionCrossing

/-!
# Uniqueness against arbitrary certified modified trajectories

A reference certificate with no grazing contacts at non-collision times
determines every other certificate with the same initial state and genuine
history-dependent gate. The comparison certificate is not assumed to have
finite collision sets on bounded horizons. Incoming left continuity closes
the supremum of agreed prefixes; the proved local crossing lemmas extend
it past both actual collisions and disabled ordinary contacts.

The nongrazing reference property is explicit here. Its almost-everywhere
construction belongs to the separate finite-history exceptional-set proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal Topology

variable {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
  {z₀ : Boltzmann.Configuration d N}

private theorem prefix_of_agreement_below
    (c c' : ModifiedDynamicsCertificate ε Pro z₀) (a : ℝ≥0)
    (hbelow : ∀ s : ℝ≥0, s < a → c.trajectory s = c'.trajectory s) :
    TrajectoryPrefixEquivalent a c.trajectory c'.trajectory := by
  have hboundary : c.trajectory a = c'.trajectory a := by
    by_cases ha : a = 0
    · subst a
      exact c.initial.trans c'.initial.symm
    · have hapos : 0 < a := pos_iff_ne_zero.mpr ha
      letI : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hapos⟩
      funext i
      have hx : Tendsto (trajectoryPosition c.trajectory i) (𝓝[<] a)
          (𝓝 (trajectoryPosition c.trajectory i a)) :=
        (c.admissible.positionContinuous i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hv : Tendsto (trajectoryVelocity c.trajectory i) (𝓝[<] a)
          (𝓝 (trajectoryVelocity c.trajectory i a)) :=
        (c.admissible.velocityLeftContinuous i a).mono_left
          (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
      have hx' : Tendsto (trajectoryPosition c'.trajectory i) (𝓝[<] a)
          (𝓝 (trajectoryPosition c'.trajectory i a)) :=
        (c'.admissible.positionContinuous i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hv' : Tendsto (trajectoryVelocity c'.trajectory i) (𝓝[<] a)
          (𝓝 (trajectoryVelocity c'.trajectory i a)) :=
        (c'.admissible.velocityLeftContinuous i a).mono_left
          (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
      have hevent : (fun s => c.trajectory s i) =ᶠ[𝓝[<] a] fun s => c'.trajectory s i := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact congrFun (hbelow s (Set.mem_Iio.mp hs)) i
      exact tendsto_nhds_unique_of_eventuallyEq (hx.prodMk_nhds hv) (hx'.prodMk_nhds hv') hevent
  apply trajectoryPrefixEquivalent_iff.mpr
  intro s hs
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact hbelow s hlt
  · exact hboundary

/-- A certified reference trajectory without grazing at non-collision
times is unique among all source certificates for the same initial state
and governing property. No local finiteness, collision-count bound, or
replacement uniqueness premise is imposed on the comparison certificate. -/
theorem ModifiedDynamicsCertificate.trajectory_eq_of_nongrazing
    (c c' : ModifiedDynamicsCertificate ε Pro z₀)
    (hng : ∀ t : ℝ≥0, ¬Boltzmann.HardSphere.CollisionAt ε c.trajectory t →
      HasNoGrazingContact ε (c.trajectory t)) : c.trajectory = c'.trajectory := by
  funext T
  by_contra hneq
  let S : Set ℝ≥0 := {t | TrajectoryPrefixEquivalent t c.trajectory c'.trajectory}
  have hzero : (0 : ℝ≥0) ∈ S := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro s hs
    have he : s = 0 := le_antisymm hs (show (0 : ℝ≥0) ≤ s from zero_le)
    subst s
    exact c.initial.trans c'.initial.symm
  have hbounded : BddAbove S := by
    refine ⟨T, ?_⟩
    intro t ht
    by_contra hnot
    exact hneq ((trajectoryPrefixEquivalent_iff.mp ht) T (lt_of_not_ge hnot).le)
  let a : ℝ≥0 := sSup S
  have hbelow : ∀ s : ℝ≥0, s < a → c.trajectory s = c'.trajectory s := by
    intro s hs
    obtain ⟨b, hb, hsb⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨0, hzero⟩) hs
    exact (trajectoryPrefixEquivalent_iff.mp hb) s hsb.le
  have ha : TrajectoryPrefixEquivalent a c.trajectory c'.trajectory :=
    prefix_of_agreement_below c c' a hbelow
  have hext : ∃ b : ℝ≥0, a < b ∧ TrajectoryPrefixEquivalent b c.trajectory c'.trajectory := by
    by_cases hc : Boltzmann.HardSphere.CollisionAt ε c.trajectory a
    · exact c.exists_prefix_extension_of_collision c' a ha hc
    · exact c.exists_prefix_extension_of_nongrazing c' a ha hc (hng a hc)
  obtain ⟨b, hab, hb⟩ := hext
  have hba : b ≤ a := le_csSup hbounded hb
  exact (not_le_of_gt hab) hba

/-- A nongrazing certificate supplies the source existence-and-uniqueness
predicate, without assuming uniqueness as a separate realization field. -/
theorem ModifiedDynamicsCertificate.wellDefinedAt_of_nongrazing
    (c : ModifiedDynamicsCertificate ε Pro z₀)
    (hng : ∀ t : ℝ≥0, ¬Boltzmann.HardSphere.CollisionAt ε c.trajectory t →
      HasNoGrazingContact ε (c.trajectory t)) : ModifiedDynamicsWellDefinedAt ε Pro z₀ := by
  exact ⟨c, fun c' => (c.trajectory_eq_of_nongrazing c' hng).symm⟩

end Boltzmann.HardSphere
