module

public import Boltzmann.HardSphere.AlexanderMatchingChronologyDomain

/-!
# Actual local original laws for a matching chronology

The actual common-clock matching candidate satisfies every field of the
existing local original-trajectory interface on its open physical horizon.
The input is only its genuine matching chronology domain: positive
diameter and horizon, actual selected-pair roots, and the whole-window
strict separation tests for unselected pairs.

All selected roots may coincide. Each particle uses exactly its own edge's
coordinate path, so another disjoint event does not change its phase or
interrupt its free derivative. Actual geometric contacts are converted to
the existing ordered or swapped pair events, with the same genuine normal
and incoming-at-root value. No global future, realization certificate,
NoSimultaneousCollisions, or strict ordering of roots is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

private theorem pairCandidate_eventuallyEq_incoming
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    {t : ℝ} (before : t < oneCollisionTime ε i j Z) :
    oneCollisionRealCandidate ε i j Z =ᶠ[𝓝 t]
      (fun s => configurationFreeTransport s Z) := by
  filter_upwards [Iio_mem_nhds before] with s hs
  exact oneCollisionRealCandidate_eq_incoming ε i j Z hs.le

private theorem pairCandidate_eventuallyEq_outgoing
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    {t : ℝ} (after : oneCollisionTime ε i j Z < t) :
    oneCollisionRealCandidate ε i j Z =ᶠ[𝓝 t]
      (fun s => configurationFreeTransport (s - oneCollisionTime ε i j Z)
        (oneCollisionRealCandidatePostState ε i j Z)) := by
  filter_upwards [Ioi_mem_nhds after] with s hs
  exact oneCollisionRealCandidate_eq_outgoing ε i j Z hs

private theorem pairCandidate_continuousAt_of_ne_root
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    {t : ℝ} (notRoot : t ≠ oneCollisionTime ε i j Z) :
    ContinuousAt (oneCollisionRealCandidate ε i j Z) t := by
  rcases lt_or_gt_of_ne notRoot with before | after
  · apply ContinuousAt.congr_of_eventuallyEq
      (g := oneCollisionRealCandidate ε i j Z)
      (f := fun s => configurationFreeTransport s Z)
    · unfold configurationFreeTransport freeTransport
      fun_prop
    · exact pairCandidate_eventuallyEq_incoming ε i j Z before
  · apply ContinuousAt.congr_of_eventuallyEq
      (g := oneCollisionRealCandidate ε i j Z)
      (f := fun s => configurationFreeTransport (s - oneCollisionTime ε i j Z)
        (oneCollisionRealCandidatePostState ε i j Z))
    · unfold configurationFreeTransport freeTransport
      fun_prop
    · exact pairCandidate_eventuallyEq_outgoing ε i j Z after

private theorem pairCandidate_velocity_leftContinuous
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    (k : Fin N) (t : ℝ) :
    ContinuousWithinAt (fun s => (oneCollisionRealCandidate ε i j Z s k).2) (Iic t) t := by
  by_cases atRoot : t = oneCollisionTime ε i j Z
  · subst t
    have limit := continuous_snd.continuousAt.tendsto.comp
      ((oneCollisionRealCandidate_tendsto_left ε i j Z).apply_nhds k)
    change Tendsto (fun s => (oneCollisionRealCandidate ε i j Z s k).2)
      (𝓝[≤] (oneCollisionTime ε i j Z))
      (𝓝 (oneCollisionRealCandidate ε i j Z (oneCollisionTime ε i j Z) k).2)
    rw [oneCollisionRealCandidate_at_root]
    simpa only [Function.comp_def] using limit
  · exact ((continuousAt_pi.mp
      (pairCandidate_continuousAt_of_ne_root ε i j Z atRoot)) k).snd.continuousWithinAt

private theorem pairCandidate_hasDerivAt_of_ne_root
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    (k : Fin N) {t : ℝ} (notRoot : t ≠ oneCollisionTime ε i j Z) :
    HasDerivAt (fun s => oneCollisionRealCandidate ε i j Z s k)
      ((oneCollisionRealCandidate ε i j Z t k).2, 0) t := by
  rcases lt_or_gt_of_ne notRoot with before | after
  · rw [oneCollisionRealCandidate_eq_incoming ε i j Z before.le]
    apply (hasDerivAt_configurationFreeTransport_time_apply Z k t).congr_of_eventuallyEq
    filter_upwards [pairCandidate_eventuallyEq_incoming ε i j Z before] with s hs
    exact congrFun hs k
  · rw [oneCollisionRealCandidate_eq_outgoing ε i j Z after]
    have elapsed : HasDerivAt (fun s : ℝ => s - oneCollisionTime ε i j Z) 1 t :=
      (hasDerivAt_id t).sub_const _
    have derivative :=
      (hasDerivAt_configurationFreeTransport_time_apply
        (oneCollisionRealCandidatePostState ε i j Z) k (t - oneCollisionTime ε i j Z)).scomp
          t elapsed
    simp only [one_smul] at derivative
    apply derivative.congr_of_eventuallyEq
    filter_upwards [pairCandidate_eventuallyEq_outgoing ε i j Z after] with s hs
    exact congrFun hs k

private theorem matchingCandidate_position_continuous
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) (i : Fin N) :
    Continuous (fun t => (matchingRealCandidate ε M Z t i).1) := by
  have inclusion : Continuous (fun t : ℝ => (Z, t)) := by fun_prop
  exact (continuousOn_matchingRealCandidate_position ε T M i).comp_continuous
    inclusion (fun t => ⟨member.2.2.1, Set.mem_univ t⟩)

private theorem matchingCandidate_velocity_leftContinuous
    {d N m : ℕ} (ε : ℝ) (M : CollisionLabelMatching N m)
    (Z : Boltzmann.Configuration d N) (i : Fin N) (t : ℝ) :
    ContinuousWithinAt (fun s => (matchingRealCandidate ε M Z s i).2) (Iic t) t := by
  by_cases hasEdge : ∃ e, M.Contains e i
  · obtain ⟨e, contains⟩ := hasEdge
    have equal : (fun s => (matchingRealCandidate ε M Z s i).2) =
        (fun s => (oneCollisionRealCandidate ε (M.left e) (M.right e) Z s i).2) := by
      funext s
      exact congrArg Prod.snd (matchingRealCandidate_apply_of_contains ε M Z s e i contains)
    rw [equal]
    exact pairCandidate_velocity_leftContinuous ε (M.left e) (M.right e) Z i t
  · have unused : ∀ e, ¬ M.Contains e i := not_exists.mp hasEdge
    have equal : (fun s => (matchingRealCandidate ε M Z s i).2) =
        (fun s => (configurationFreeTransport s Z i).2) := by
      funext s
      exact congrArg Prod.snd (matchingRealCandidate_apply_unused ε M Z s i unused)
    rw [equal]
    exact (show Continuous (fun s : ℝ => (configurationFreeTransport s Z i).2) by
      unfold configurationFreeTransport freeTransport
      fun_prop).continuousAt.continuousWithinAt

private theorem matchingCandidate_particleCollision_at_root
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) (e : Fin m) (i : Fin N)
    (contains : M.Contains e i)
    (atRoot : t = oneCollisionTime ε (M.left e) (M.right e) Z) :
    RealTimeOriginalParticleCollisionAt ε (matchingRealCandidate ε M Z) i t := by
  subst t
  rcases contains with rfl | rfl
  · exact ⟨M.right e, oneCollisionNormal ε (M.left e) (M.right e) Z,
      matchingRealCandidate_selectedCollision member.1 M Z e (member.2.2.1 e)⟩
  · exact ⟨M.left e, -oneCollisionNormal ε (M.left e) (M.right e) Z,
      matchingRealCandidate_swappedCollision member.1 M Z e (member.2.2.1 e)⟩

private theorem matchingCandidate_hasDerivAt_of_noCollision
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) (i : Fin N)
    (noCollision : ¬ RealTimeOriginalParticleCollisionAt ε (matchingRealCandidate ε M Z) i t) :
    HasDerivAt (fun s => matchingRealCandidate ε M Z s i)
      ((matchingRealCandidate ε M Z t i).2, 0) t := by
  by_cases hasEdge : ∃ e, M.Contains e i
  · obtain ⟨e, contains⟩ := hasEdge
    have notRoot : t ≠ oneCollisionTime ε (M.left e) (M.right e) Z := by
      intro atRoot
      exact noCollision (matchingCandidate_particleCollision_at_root member e i contains atRoot)
    have derivative := pairCandidate_hasDerivAt_of_ne_root
      ε (M.left e) (M.right e) Z i notRoot
    rw [matchingRealCandidate_apply_of_contains ε M Z t e i contains]
    apply derivative.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s =>
      matchingRealCandidate_apply_of_contains ε M Z s e i contains
  · have unused : ∀ e, ¬ M.Contains e i := not_exists.mp hasEdge
    rw [matchingRealCandidate_apply_unused ε M Z t i unused]
    apply (hasDerivAt_configurationFreeTransport_time_apply Z i t).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => matchingRealCandidate_apply_unused ε M Z s i unused

private theorem matchingCandidate_particleCollision_iff_discontinuous
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) (i : Fin N) :
    RealTimeOriginalParticleCollisionAt ε (matchingRealCandidate ε M Z) i t ↔
      ¬ ContinuousAt (fun s => (matchingRealCandidate ε M Z s i).2) t := by
  constructor
  · rintro ⟨j, ω, event⟩
    exact event.firstDiscontinuous
  · intro discontinuous
    by_contra noCollision
    exact discontinuous (matchingCandidate_hasDerivAt_of_noCollision member i noCollision).continuousAt.snd

private theorem matchingCandidate_contact_is_collision
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M)
    (ht : t ∈ Icc (0 : ℝ) T) {i j : Fin N} {ω : Boltzmann.Velocity d}
    (distinct : i ≠ j)
    (contact : ContactAtNormal ε (matchingRealCandidate ε M Z t i).1
      (matchingRealCandidate ε M Z t j).1 ω) :
    RealTimeOriginalCollisionAtPair ε (matchingRealCandidate ε M Z) t i j ω := by
  obtain ⟨e, pair, atRoot⟩ := (matchingChronologyDomain_contact_iff member ht i j distinct).mp
    (contactAtNormal_dist member.1.le contact)
  subst t
  have actual := matchingRealCandidate_selectedCollision member.1 M Z e (member.2.2.1 e)
  rcases pair with ⟨first, second⟩ | ⟨first, second⟩
  · subst i
    subst j
    have normal : ω = oneCollisionNormal ε (M.left e) (M.right e) Z :=
      contactAtNormal_normal_unique member.1.ne' contact actual.contact
    subst ω
    exact actual
  · subst i
    subst j
    have normal : ω = -oneCollisionNormal ε (M.left e) (M.right e) Z :=
      contactAtNormal_normal_unique member.1.ne' contact actual.swap.contact
    subst ω
    exact actual.swap

/-- Membership in the genuine matching chronology domain constructs all
seven existing local original laws on `(0,T)`. This includes simultaneous
disjoint events and their true incoming values, without an original-path,
global-future, no-simultaneity, or root-ordering premise. -/
theorem originalOnOpenInterval_matchingRealCandidate
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    OriginalHardSphereTrajectoryOnOpenInterval ε (matchingRealCandidate ε M Z) 0 T where
  intervalNonempty := member.2.1
  remainsNonoverlapping t ht := matchingChronologyDomain_nonoverlap member ⟨ht.1.le, ht.2.le⟩
  positionContinuous i t _ht := (matchingCandidate_position_continuous member i).continuousAt
  velocityLeftContinuous i t _ht := matchingCandidate_velocity_leftContinuous ε M Z i t
  contact_is_collision := by
    intro t ht i j ω distinct contact
    exact matchingCandidate_contact_is_collision member ⟨ht.1.le, ht.2.le⟩ distinct contact
  particleCollision_iff_velocityDiscontinuous i t _ht :=
    matchingCandidate_particleCollision_iff_discontinuous member i
  freeFlight i t _ht noCollision := matchingCandidate_hasDerivAt_of_noCollision member i noCollision

end Boltzmann.HardSphere
