module

public import Boltzmann.HardSphere.AlexanderOriginalFreeFlightComparison
public import Boltzmann.HardSphere.AlexanderOriginalBranchChronology
public import Boltzmann.HardSphere.AlexanderOneCollisionSeparation

/-!
# Recognizing a one-collision chronology along an actual original trajectory

The actual incoming and outgoing prefixes are identified by geometric
contact exclusion and the proved minimal-actual-event comparison theorem.
The collision value is incoming, and the closed horizon endpoint is kept.
No freely continued comparison path is certified as a global original.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- The chronology condition and smaller-root geometry give strict
separation of every distinct pair throughout the actual incoming flight,
strictly before its contact endpoint. No particle-pair case is omitted. -/
theorem oneCollisionChronologyDomain_separated_incoming
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j)
    {s : ℝ} (nonnegative : 0 ≤ s) (before : s < oneCollisionTime ε i j Z)
    (k l : Fin N) (distinct : k ≠ l) :
    ε < dist (configurationFreeTransport s Z k).1
      (configurationFreeTransport s Z l).1 := by
  by_cases selected : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
  · rcases selected with ⟨first, second⟩ | ⟨first, second⟩
    · rw [first, second]
      exact oneCollisionDomain_selected_separated_before hZ.1 i j Z hZ.2.2.2.1 s before
    · rw [first, second, dist_comm]
      exact oneCollisionDomain_selected_separated_before hZ.1 i j Z hZ.2.2.2.1 s before
  · have rootPositive : 0 < oneCollisionTime ε i j Z := hZ.2.2.2.1.2.2.1
    have parameter : s / oneCollisionTime ε i j Z ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg nonnegative rootPositive.le, (div_le_one rootPositive).mpr before.le⟩
    have separated := (hZ.2.2.2.2 k l distinct selected
      (s / oneCollisionTime ε i j Z) parameter).1
    simpa only [oneCollisionIncomingFlight, div_mul_cancel₀ _ rootPositive.ne'] using separated

/-- The chronology condition and strict reflected sign give strict
separation of every distinct pair at every positive outgoing elapsed time
up to and including the full horizon endpoint. -/
theorem oneCollisionChronologyDomain_separated_outgoing
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j)
    {s : ℝ} (positive : 0 < s) (before : s ≤ T - oneCollisionTime ε i j Z)
    (k l : Fin N) (distinct : k ≠ l) :
    let W := configurationCollisionUpdate
      (configurationFreeTransport (oneCollisionTime ε i j Z) Z) i j
      (oneCollisionNormal ε i j Z)
    ε < dist (configurationFreeTransport s W k).1
      (configurationFreeTransport s W l).1 := by
  by_cases selected : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
  · rcases selected with ⟨first, second⟩ | ⟨first, second⟩
    · rw [first, second]
      exact oneCollisionDomain_selected_separated_after hZ.1 i j hZ.2.1 Z hZ.2.2.2.1 s
        positive
    · rw [first, second]
      dsimp only
      rw [dist_comm]
      exact oneCollisionDomain_selected_separated_after hZ.1 i j hZ.2.1 Z hZ.2.2.2.1 s positive
  · have tailPositive : 0 < T - oneCollisionTime ε i j Z :=
      sub_pos.mpr hZ.2.2.2.1.2.2.2
    have parameter : s / (T - oneCollisionTime ε i j Z) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg positive.le tailPositive.le, (div_le_one tailPositive).mpr before⟩
    have separated := (hZ.2.2.2.2 k l distinct selected
      (s / (T - oneCollisionTime ε i j Z)) parameter).2
    simpa only [oneCollisionOutgoingFlight, div_mul_cancel₀ _ tailPositive.ne'] using separated

/-- The actual incoming prefix agrees with the prescribed free flight
through the incoming value at the selected contact time. -/
theorem OriginalHardSphereTrajectory.oneCollisionChronology_incoming
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (original : OriginalHardSphereTrajectory ε Z γ)
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    ∀ t : ℝ≥0, (t : ℝ) ≤ oneCollisionTime ε i j Z →
      γ t = configurationFreeTransport (t : ℝ) Z := by
  let a : ℝ≥0 := ⟨oneCollisionTime ε i j Z, hZ.2.2.2.1.2.2.1.le⟩
  have positive : 0 < a := hZ.2.2.2.1.2.2.1
  have noZero : ¬ OriginalCollisionAt ε γ 0 := by
    rintro ⟨k, l, ω, actual⟩
    have strict := oneCollisionChronologyDomain_separated_incoming hZ
      (s := 0) le_rfl hZ.2.2.2.1.2.2.1 k l actual.distinct
    have distance := contactAtNormal_dist hZ.1.le actual.contact
    rw [original.initial] at distance
    have strict' : ε < dist (Z k).1 (Z l).1 := by
      simpa [configurationFreeTransport, freeTransport] using strict
    change dist (Z k).1 (Z l).1 = ε at distance
    exact (ne_of_gt strict') distance
  have outgoing : ∀ k, HasOutgoingVelocityAt γ k 0 (Z k).2 := by
    intro k
    have continuous : VelocityContinuousAt γ k 0 := by
      by_contra discontinuous
      obtain ⟨l, ω, actual⟩ :=
        (original.particleCollision_iff_velocityDiscontinuous k 0).mpr discontinuous
      exact noZero ⟨k, l, ω, actual⟩
    have limit : HasOutgoingVelocityAt γ k 0 (γ 0 k).2 :=
      continuous.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [original.initial] using limit
  have startState : (fun k => ((γ 0 k).1, (Z k).2)) = Z := by
    rw [original.initial]
  have comparison := original.collisionFree_and_affine_of_geometric_freeFlight hZ.1 positive
    (fun k => (Z k).2) outgoing (by
      intro s hs k l distinct
      have before : (s : ℝ) < oneCollisionTime ε i j Z := hs.2
      have strict := oneCollisionChronologyDomain_separated_incoming hZ s.property before
        k l distinct
      rw [startState, NNReal.coe_zero, sub_zero]
      exact ne_of_gt strict)
  intro t bound
  by_cases zero : t = 0
  · subst t
    calc
      γ 0 = Z := original.initial
      _ = configurationFreeTransport 0 Z := by
        funext k
        exact (freeTransport_zero (Z k)).symm
  · have after : 0 < t := pos_iff_ne_zero.mpr zero
    have before : t ≤ a := bound
    have state := comparison.2 t ⟨after, before⟩
    rw [startState, NNReal.coe_zero, sub_zero] at state
    exact state

/-- A geometric one-collision chronology gives both exact phase formulas
on the actual original prefix. The contact time belongs to the incoming
formula only; the outgoing formula starts strictly after it and includes
the finite horizon endpoint. No global comparison trajectory is supplied. -/
theorem OriginalHardSphereTrajectory.oneCollisionChronology_phases
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (original : OriginalHardSphereTrajectory ε Z γ)
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    (∀ t : ℝ≥0, (t : ℝ) ≤ oneCollisionTime ε i j Z →
      γ t = configurationFreeTransport (t : ℝ) Z) ∧
    (∀ t : ℝ≥0, oneCollisionTime ε i j Z < (t : ℝ) → (t : ℝ) ≤ T →
      γ t = configurationFreeTransport ((t : ℝ) - oneCollisionTime ε i j Z)
        (configurationCollisionUpdate
          (configurationFreeTransport (oneCollisionTime ε i j Z) Z) i j
          (oneCollisionNormal ε i j Z))) := by
  have incoming := original.oneCollisionChronology_incoming hZ
  refine ⟨incoming, ?_⟩
  let a : ℝ≥0 := ⟨oneCollisionTime ε i j Z, hZ.2.2.2.1.2.2.1.le⟩
  let b : ℝ≥0 := ⟨T, hZ.2.2.1.le⟩
  let ω := oneCollisionNormal ε i j Z
  let W := configurationCollisionUpdate (γ a) i j ω
  have hab : a < b := hZ.2.2.2.1.2.2.2
  have stateAtContact : γ a =
      configurationFreeTransport (oneCollisionTime ε i j Z) Z := incoming a le_rfl
  have selected := oneCollisionDomain_precollisional hZ.1 i j Z hZ.2.2.2.1
  have contact : ContactAtNormal ε (γ a i).1 (γ a j).1 ω := by
    rw [stateAtContact]
    exact selected.1.1
  have actual := original.contact_is_collision hZ.2.1 contact
  have outgoing : ∀ k, HasOutgoingVelocityAt γ k a (W k).2 := by
    intro k
    by_cases first : k = i
    · subst k
      rw [show W i = (phaseCollisionMap (γ a i) (γ a j) ω).1 from
        configurationCollisionUpdate_apply_first _ i j ω hZ.2.1]
      exact actual.hasOutgoingVelocity_first
    · by_cases second : k = j
      · subst k
        rw [show W j = (phaseCollisionMap (γ a i) (γ a j) ω).2 from
          configurationCollisionUpdate_apply_second _ i j ω]
        change HasOutgoingVelocityAt γ j a (postPartnerVelocity (γ a i).2 (γ a j).2 ω)
        simpa only [postVelocity_swap_neg, Boltzmann.velocity] using
          actual.swap.hasOutgoingVelocity_first
      · have noParticle : ¬ OriginalParticleCollisionAt ε γ k a := by
          rintro ⟨l, η, event⟩
          have other : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) := by
            rintro (pair | pair)
            · exact first pair.1
            · exact second pair.1
          have excluded := oneCollisionChronologyDomain_noOtherIncomingContact hZ
            event.distinct other (u := 1) ⟨by norm_num, le_rfl⟩ η
          apply excluded
          have observed := event.contact
          rw [stateAtContact] at observed
          simpa only [oneCollisionIncomingFlight, one_mul, Boltzmann.position] using observed
        have continuous : VelocityContinuousAt γ k a := by
          by_contra discontinuous
          exact noParticle
            ((original.particleCollision_iff_velocityDiscontinuous k a).mpr discontinuous)
        rw [show W k = γ a k from
          configurationCollisionUpdate_apply_other _ i j k ω first second]
        exact continuous.tendsto.mono_left nhdsWithin_le_nhds
  have startState : (fun k => ((γ a k).1, (W k).2)) = W := by
    funext k
    apply Prod.ext
    · exact (position_configurationCollisionUpdate (γ a) i j k ω hZ.2.1).symm
    · rfl
  have updatedState : W = configurationCollisionUpdate
      (configurationFreeTransport (oneCollisionTime ε i j Z) Z) i j
      (oneCollisionNormal ε i j Z) := by
    dsimp only [W]
    rw [stateAtContact]
  have comparison := original.collisionFree_and_affine_of_geometric_freeFlight hZ.1 hab
    (fun k => (W k).2) outgoing (by
      intro t ht k l distinct
      have after : 0 < (t : ℝ) - oneCollisionTime ε i j Z :=
        sub_pos.mpr (show oneCollisionTime ε i j Z < (t : ℝ) from ht.1)
      have before : (t : ℝ) - oneCollisionTime ε i j Z ≤ T - oneCollisionTime ε i j Z :=
        sub_le_sub_right (show (t : ℝ) ≤ T from ht.2.le) _
      have strict := oneCollisionChronologyDomain_separated_outgoing hZ after before k l distinct
      rw [startState, updatedState]
      exact ne_of_gt strict)
  intro t after before
  have state := comparison.2 t ⟨after, before⟩
  rw [startState, updatedState] at state
  exact state

/-- The actual finite-horizon original evolution equals the genuine
one-collision branch on its full chronology domain. The positive horizon
is embedded into nonnegative time without changing the physical clock. -/
theorem OriginalHardSphereTrajectory.eq_oneCollisionBranch_of_chronology
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (original : OriginalHardSphereTrajectory ε Z γ)
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    γ T.toNNReal = oneCollisionBranch ε T i j Z := by
  have time : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hZ.2.2.1.le
  have phases := original.oneCollisionChronology_phases hZ
  have state := phases.2 T.toNNReal (by simpa only [time] using hZ.2.2.2.1.2.2.2)
    (by simpa only [time] using (le_refl T))
  have selected := oneCollisionDomain_precollisional hZ.1 i j Z hZ.2.2.2.1
  have branch := oneCollisionBranch_eq_of_strictContact hZ.1 Z i j hZ.2.1
    (oneCollisionNormal ε i j Z) selected.1.1 selected.2
    hZ.2.2.2.1.2.2.1 hZ.2.2.2.1.2.2.2
  rw [time] at state
  exact state.trans branch.symm

/-- The actual original collision carrier on the closed finite horizon is
exactly the singleton containing the selected root. In particular the
horizon endpoint has not been dropped from the event comparison. -/
theorem OriginalHardSphereTrajectory.oneCollisionChronology_collisionTimes
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (original : OriginalHardSphereTrajectory ε Z γ)
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    originalCollisionTimes ε γ ∩ Iic T.toNNReal =
      {(oneCollisionTime ε i j Z).toNNReal} := by
  have rootTime : ((oneCollisionTime ε i j Z).toNNReal : ℝ) =
      oneCollisionTime ε i j Z :=
    Real.coe_toNNReal _ hZ.2.2.2.1.2.2.1.le
  have finalTime : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hZ.2.2.1.le
  have phases := original.oneCollisionChronology_phases hZ
  ext t
  constructor
  · rintro ⟨⟨k, l, ω, actual⟩, bound⟩
    have boundReal : (t : ℝ) ≤ T := by
      have coeBound : (t : ℝ) ≤ (T.toNNReal : ℝ) := bound
      simpa only [finalTime] using coeBound
    have distance := contactAtNormal_dist hZ.1.le actual.contact
    rcases lt_trichotomy (t : ℝ) (oneCollisionTime ε i j Z) with before | equal | after
    · have state := phases.1 t before.le
      have strict := oneCollisionChronologyDomain_separated_incoming hZ t.property before
        k l actual.distinct
      rw [state] at distance
      exact False.elim ((ne_of_gt strict) distance)
    · apply Set.mem_singleton_iff.mpr
      apply NNReal.coe_injective
      simpa only [rootTime] using equal
    · have state := phases.2 t after boundReal
      have strict := oneCollisionChronologyDomain_separated_outgoing hZ
        (sub_pos.mpr after) (sub_le_sub_right boundReal _) k l actual.distinct
      rw [state] at distance
      exact False.elim ((ne_of_gt strict) distance)
  · intro member
    have equal := Set.mem_singleton_iff.mp member
    subst t
    have state := phases.1 (oneCollisionTime ε i j Z).toNNReal
      (by simpa only [rootTime] using (le_refl (oneCollisionTime ε i j Z)))
    rw [rootTime] at state
    have selected := oneCollisionDomain_precollisional hZ.1 i j Z hZ.2.2.2.1
    have contact : ContactAtNormal ε
        (γ (oneCollisionTime ε i j Z).toNNReal i).1
        (γ (oneCollisionTime ε i j Z).toNNReal j).1 (oneCollisionNormal ε i j Z) := by
      rw [state]
      exact selected.1.1
    refine ⟨⟨i, j, oneCollisionNormal ε i j Z,
      original.contact_is_collision hZ.2.1 contact⟩, ?_⟩
    change ((oneCollisionTime ε i j Z).toNNReal : ℝ) ≤ (T.toNNReal : ℝ)
    rw [rootTime, finalTime]
    exact hZ.2.2.2.1.2.2.2.le

end Boltzmann.HardSphere
