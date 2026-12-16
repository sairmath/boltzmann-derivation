module

public import Boltzmann.HardSphere.AlexanderOriginalLocalUniqueness

/-!
# Uniqueness of literal original trajectories

The agreed-prefix supremum argument compares arbitrary Definition 1.1
trajectories, rather than first assuming that the comparison path has a
modified-dynamics certificate. Position continuity and the incoming
left-continuous velocity convention close the agreed prefix. The proved
source-level right germ then extends it. No collision-count, discreteness,
no-simultaneity, or geometric-uniqueness premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal Topology

private theorem original_eq_at_of_eq_before
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ η : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    (other : OriginalHardSphereTrajectory ε Z η) (a : ℝ≥0)
    (before : ∀ s : ℝ≥0, s < a → γ s = η s) : γ a = η a := by
  by_cases zero : a = 0
  · subst a
    exact original.initial.trans other.initial.symm
  · have positive : 0 < a := pos_iff_ne_zero.mpr zero
    letI : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, positive⟩
    funext i
    have position : Tendsto (trajectoryPosition γ i) (𝓝[<] a)
        (𝓝 (trajectoryPosition γ i a)) :=
      (original.positionContinuous i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have velocity : Tendsto (trajectoryVelocity γ i) (𝓝[<] a)
        (𝓝 (trajectoryVelocity γ i a)) :=
      (original.velocityLeftContinuous i a).mono_left
        (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
    have position' : Tendsto (trajectoryPosition η i) (𝓝[<] a)
        (𝓝 (trajectoryPosition η i a)) :=
      (other.positionContinuous i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have velocity' : Tendsto (trajectoryVelocity η i) (𝓝[<] a)
        (𝓝 (trajectoryVelocity η i a)) :=
      (other.velocityLeftContinuous i a).mono_left
        (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
    have agreement : (fun s => γ s i) =ᶠ[𝓝[<] a] fun s => η s i := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact congrFun (before s (Set.mem_Iio.mp hs)) i
    exact tendsto_nhds_unique_of_eventuallyEq
      (position.prodMk_nhds velocity) (position'.prodMk_nhds velocity') agreement

/-- Any two literal original hard-sphere trajectories with the same
initial state are equal, for positive diameter. This is uniqueness among
all source trajectories, not merely among constructed or separately
certified regular ones. The source existence theorem supplies the
dimension and exceptional-set restrictions where a trajectory exists. -/
theorem OriginalHardSphereTrajectory.trajectory_eq
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ η : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    (other : OriginalHardSphereTrajectory ε Z η) (hε : 0 < ε) : γ = η := by
  funext T
  by_contra different
  let S : Set ℝ≥0 := {t | ∀ s : ℝ≥0, s ≤ t → γ s = η s}
  have zero : (0 : ℝ≥0) ∈ S := by
    intro s hs
    have hs0 : s = 0 := le_antisymm hs (show (0 : ℝ≥0) ≤ s from zero_le)
    subst s
    exact original.initial.trans other.initial.symm
  have bounded : BddAbove S := by
    refine ⟨T, ?_⟩
    intro t ht
    by_contra not_le
    exact different (ht T (lt_of_not_ge not_le).le)
  let a : ℝ≥0 := sSup S
  have before : ∀ s : ℝ≥0, s < a → γ s = η s := by
    intro s hs
    obtain ⟨b, hb, hsb⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨0, zero⟩) hs
    exact hb s hsb.le
  have boundary : γ a = η a := original_eq_at_of_eq_before original other a before
  obtain ⟨b, hab, agreement⟩ := original.exists_agreement_right_interval other hε a boundary
  have member : b ∈ S := by
    intro s hs
    rcases lt_trichotomy s a with hlt | rfl | hgt
    · exact before s hlt
    · exact boundary
    · exact agreement s ⟨hgt.le, hs⟩
  exact (not_le_of_gt hab) (le_csSup bounded member)

end Boltzmann.HardSphere
