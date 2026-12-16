module

public import Boltzmann.HardSphere.ExtendedSeparationFinite

/-!
# Actual E-domain preservation from strictly separated initial particles

Locked source: arXiv:2408.07818v3, Definitions 1.1 and 3.7, Remark 4.2,
and the COMPLETE Proposition 4.5 proof in Appendix A, printed pages 3--4,
27, 35 and 186--188. The initial hypothesis is STRICT separation of every
distinct pair. The conclusion retains the original NON-STRICT domain.

Finite actual collisions supply the interval induction. Its stronger
boundary invariant says that every contact is an actual pair collision.
At a right endpoint, separation on the preceding affine interval forces
the incoming radial coefficient to be nonpositive. The actual E rule then
supplies that collision. Exactly-two-jump rigidity derives contact matching
at each induction boundary, where the existing outgoing-scattering interval
theorem applies. Matching is not an external regularity assumption.

The right-endpoint helper uses incoming velocity LEFT continuity, not the
outgoing velocity at that endpoint. Zero initial time, closed terminal
collision values, empty particle sets and singleton particle sets remain.
No assertion says that arbitrary non-strict separation at an arbitrary
starting time is preserved. No AE argument, ordinary-flow equality, BFK
bound, new trajectory, or strengthened Alexander field occurs here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal InnerProductSpace Topology

noncomputable section

private theorem inner_nonpos_of_left_affine_separation
    {d : ℕ} (relative slope : Position d) {width : ℝ}
    (positive : 0 < width)
    (separated : ∀ h ∈ Ioo (0 : ℝ) width,
      ‖relative‖ ≤ ‖relative - h • slope‖) :
    ⟪slope, relative⟫_ℝ ≤ 0 := by
  have inequalities : ∀ᶠ h : ℝ in 𝓝[>] 0,
      2 * ⟪relative, slope⟫_ℝ ≤ h * ‖slope‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds positive)] with h hpos hsmall
    change 0 < h at hpos
    have square := pow_le_pow_left₀ (norm_nonneg relative)
      (separated h ⟨hpos, hsmall⟩) 2
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hpos] at square
    have product : 0 ≤ h * (h * ‖slope‖ ^ 2 - 2 * ⟪relative, slope⟫_ℝ) := by
      nlinarith only [square]
    have factor := nonneg_of_mul_nonneg_right product hpos
    linarith only [factor]
  have limit : Tendsto (fun h : ℝ => h * ‖slope‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have continuous : Continuous (fun h : ℝ => h * ‖slope‖ ^ 2) := by fun_prop
    simpa only [zero_mul] using
      (continuous.continuousAt.continuousWithinAt.tendsto :
        Tendsto (fun h : ℝ => h * ‖slope‖ ^ 2) (𝓝[>] 0)
          (𝓝 ((0 : ℝ) * ‖slope‖ ^ 2)))
  have bound : 2 * ⟪relative, slope⟫_ℝ ≤ 0 := ge_of_tendsto limit inequalities
  rw [real_inner_comm]
  linarith only [bound]

private theorem incoming_freeTransport_of_collisionFreeInterval
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {a b : ℝ≥0} (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (particle : Fin N) {time : ℝ≥0} (inside : time ∈ Ioc a b) :
    certificate.trajectory time particle =
      Kinetic.freeTransport ((time : ℝ) - (b : ℝ)) (certificate.trajectory b particle) := by
  let flight := certificate.freeFlightTrajectory particle (interval.particle particle)
  let phase := flight.virtualPhase
  have affine : Continuous (fun t : ℝ≥0 => Kinetic.freeTransport (t : ℝ) phase) := by
    unfold Kinetic.freeTransport
    fun_prop
  have reader : EqOn (fun t => certificate.trajectory t particle)
      (fun t => Kinetic.freeTransport (t : ℝ) phase) (Ioo a b) :=
    fun _ member => flight.eq_freeTransport_virtualPhase member
  haveI : NeBot (𝓝[Ioo a b] b) := right_nhdsWithin_Ioo_neBot interval.1
  have positionLimit : Tendsto (trajectoryPosition certificate.trajectory particle)
      (𝓝[Ioo a b] b) (𝓝 (trajectoryPosition certificate.trajectory particle b)) :=
    (certificate.admissible.positionContinuous particle).continuousAt.continuousWithinAt.tendsto
  have velocityLimit : Tendsto (trajectoryVelocity certificate.trajectory particle)
      (𝓝[Ioo a b] b) (𝓝 (trajectoryVelocity certificate.trajectory particle b)) :=
    (certificate.admissible.velocityLeftContinuous particle b).tendsto.mono_left
      (nhdsWithin_mono b (fun _ member => member.2.le))
  have incomingLimit : Tendsto (fun t => certificate.trajectory t particle)
      (𝓝[Ioo a b] b) (𝓝 (certificate.trajectory b particle)) := by
    simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
      Boltzmann.velocity, Prod.mk.eta] using positionLimit.prodMk_nhds velocityLimit
  have atRight : certificate.trajectory b particle = Kinetic.freeTransport (b : ℝ) phase :=
    tendsto_nhds_unique_of_eventuallyEq incomingLimit
      affine.continuousAt.continuousWithinAt.tendsto
      (reader.eventuallyEq_of_mem self_mem_nhdsWithin)
  by_cases before : time < b
  · have atTime : certificate.trajectory time particle =
        Kinetic.freeTransport (time : ℝ) phase := reader ⟨inside.1, before⟩
    rw [atTime, atRight,
      ← Kinetic.freeTransport_add, sub_add_cancel]
  · have equal : time = b := le_antisymm inside.2 (le_of_not_gt before)
    rw [equal, sub_self, Kinetic.freeTransport_zero]

/-- A contact at the right endpoint of a separated actual free-flight
interval is genuinely incoming, with the paper's non-strict radial sign.
The governing rule is arbitrary; no outgoing value replaces the endpoint. -/
theorem ModifiedDynamicsCertificate.precollisionalAt_right_of_collisionFreeInterval_of_separated
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {a b : ℝ≥0} {i j : Fin N}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (separated : ∀ time ∈ Ioo a b,
      epsilon ≤ dist (position (certificate.trajectory time i))
        (position (certificate.trajectory time j)))
    (contact : ActiveContact epsilon (certificate.trajectory b) i j) :
    ∃ normal : Velocity d,
      PrecollisionalAt epsilon certificate.trajectory b i j normal := by
  let relative := position (certificate.trajectory b i) - position (certificate.trajectory b j)
  let slope := velocity (certificate.trajectory b i) - velocity (certificate.trajectory b j)
  have width : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr interval.1)
  have radius : ‖relative‖ = epsilon := by
    simpa only [relative, dist_eq_norm] using contact.2
  have radial : ⟪slope, relative⟫_ℝ ≤ 0 := by
    apply inner_nonpos_of_left_affine_separation relative slope width
    intro h hsmall
    have nonnegative : 0 ≤ (b : ℝ) - h := by
      have nonnegativeA := a.2
      linarith only [hsmall.2, nonnegativeA]
    let time : ℝ≥0 := ⟨(b : ℝ) - h, nonnegative⟩
    have inside : time ∈ Ioo a b := by
      constructor
      · apply NNReal.coe_lt_coe.mp
        change (a : ℝ) < (b : ℝ) - h
        linarith only [hsmall.2]
      · apply NNReal.coe_lt_coe.mp
        change (b : ℝ) - h < (b : ℝ)
        linarith only [hsmall.1]
    have first := incoming_freeTransport_of_collisionFreeInterval
      certificate interval i ⟨inside.1, inside.2.le⟩
    have second := incoming_freeTransport_of_collisionFreeInterval
      certificate interval j ⟨inside.1, inside.2.le⟩
    have elapsed : (time : ℝ) - (b : ℝ) = -h := by
      change (b : ℝ) - h - (b : ℝ) = -h
      ring
    have difference : position (certificate.trajectory time i) -
        position (certificate.trajectory time j) = relative - h • slope := by
      rw [first, second]
      change ((certificate.trajectory b i).1 + ((time : ℝ) - (b : ℝ)) •
        (certificate.trajectory b i).2) -
        ((certificate.trajectory b j).1 + ((time : ℝ) - (b : ℝ)) •
          (certificate.trajectory b j).2) = relative - h • slope
      rw [elapsed]
      dsimp only [relative, slope, position, velocity]
      module
    have lower := separated time inside
    rw [dist_eq_norm, difference] at lower
    rw [radius]
    exact lower
  obtain ⟨normal, normalContact⟩ :=
    (exists_contactAtNormal_iff_dist_eq certificate.diameter_positive _ _).mpr contact.2
  refine ⟨normal, contact.1, normalContact, ?_⟩
  have scaled : epsilon * collisionCoefficient
      (velocity (certificate.trajectory b i))
      (velocity (certificate.trajectory b j)) normal ≤ 0 := by
    change epsilon * ⟪slope, normal⟫_ℝ ≤ 0
    rw [← real_inner_smul_right, ← normalContact.1]
    exact radial
  exact nonpos_of_mul_nonpos_right scaled certificate.diameter_positive

private theorem matching_of_all_contacts_collide
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {time : ℝ≥0}
    (collide : ∀ i j : Fin N, ActiveContact epsilon (gamma time) i j →
      ∃ normal : Velocity d, CollisionAtPair epsilon gamma time i j normal) :
    ActiveContactsFormMatching epsilon (gamma time) := by
  intro i j k first second
  obtain ⟨normal, firstCollision⟩ := collide i j first
  obtain ⟨otherNormal, secondCollision⟩ := collide i k second
  rcases firstCollision.eq_or_swap secondCollision with same | swapped
  · exact same.2
  · exact (second.1 swapped.1).elim

/-- The finite-horizon invariant preserves original closed D_N AND makes
every actual contact an actual pair collision. Both conclusions are derived
from strictly separated initial particles without contact-regularity input. -/
theorem ExtendedDynamicsCertificate.nonoverlap_and_contacts_collide_on_finite_horizon_of_strict_initial
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {T time : ℝ≥0}
    (finite : (collisionTimesUpTo epsilon certificate.trajectory T).Finite)
    (strictInitial : ∀ i j : Fin N, i ≠ j →
      epsilon < dist (position (initial i)) (position (initial j)))
    (timeBound : time ≤ T) :
    Nonoverlap epsilon (certificate.trajectory time) ∧
      ∀ i j : Fin N, ActiveContact epsilon (certificate.trajectory time) i j →
        ∃ normal : Velocity d, CollisionAtPair epsilon certificate.trajectory time i j normal := by
  let P : ℝ≥0 → Prop := fun a =>
    Nonoverlap epsilon (certificate.trajectory a) ∧
      ∀ i j : Fin N, ActiveContact epsilon (certificate.trajectory a) i j →
        ∃ normal : Velocity d, CollisionAtPair epsilon certificate.trajectory a i j normal
  have initialInvariant : P 0 := by
    constructor
    · intro i j different
      rw [certificate.initial]
      exact (strictInitial i j different).le
    · intro i j contact
      have equal := contact.2
      rw [certificate.initial] at equal
      exact ((ne_of_gt (strictInitial i j contact.1)) equal).elim
  have step (a b : ℝ≥0) (ordered : a < b) (bounded : b ≤ T)
      (free : ∀ u ∈ Ioo a b,
        u ∉ collisionTimesUpTo epsilon certificate.trajectory T)
      (previous : P a) : P b := by
    have interval : CollisionFreeInterval epsilon certificate.trajectory a b := by
      refine ⟨ordered, Set.disjoint_left.mpr ?_⟩
      intro u inside collision
      exact free u inside ⟨collision, inside.2.le.trans bounded⟩
    have matching : ActiveContactsFormMatching epsilon (certificate.trajectory a) :=
      matching_of_all_contacts_collide previous.2
    have separated (u : ℝ≥0) (inside : u ∈ Icc a b) :
        Nonoverlap epsilon (certificate.trajectory u) := by
      intro i j different
      exact certificate.separated_on_collisionFreeInterval interval matching different
        (previous.1 i j different) inside
    refine ⟨separated b ⟨ordered.le, le_rfl⟩, ?_⟩
    intro i j contact
    apply (certificate.exists_collisionAtPair_iff_precollisional b contact.1).mpr
    exact certificate.precollisionalAt_right_of_collisionFreeInterval_of_separated interval
      (fun u inside => separated u ⟨inside.1.le, inside.2.le⟩ i j contact.1) contact
  exact propagate_on_interval_of_finite_breaks
    (collisionTimesUpTo epsilon certificate.trajectory T) finite P step
    (show 0 ≤ time from bot_le) timeBound initialInvariant

/-- Every actual E trajectory with finite collisions through T preserves
the original closed D_N through T when ALL distinct initial pairs are
strictly separated. No matching-contact or singularity-avoidance input. -/
theorem ExtendedDynamicsCertificate.nonoverlap_on_finite_horizon_of_strict_initial
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {T time : ℝ≥0}
    (finite : (collisionTimesUpTo epsilon certificate.trajectory T).Finite)
    (strictInitial : ∀ i j : Fin N, i ≠ j →
      epsilon < dist (position (initial i)) (position (initial j)))
    (timeBound : time ≤ T) :
    Nonoverlap epsilon (certificate.trajectory time) :=
  (certificate.nonoverlap_and_contacts_collide_on_finite_horizon_of_strict_initial
    finite strictInitial timeBound).1

/-- Finite collisions on every bounded horizon suffice for ALL-time
closed-domain preservation from strictly separated initial particles. -/
theorem ExtendedDynamicsCertificate.nonoverlap_of_strict_initial
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (finite : ∀ horizon : ℝ≥0,
      (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite)
    (strictInitial : ∀ i j : Fin N, i ≠ j →
      epsilon < dist (position (initial i)) (position (initial j)))
    (time : ℝ≥0) : Nonoverlap epsilon (certificate.trajectory time) :=
  certificate.nonoverlap_on_finite_horizon_of_strict_initial
    (finite time) strictInitial le_rfl

end

end Boltzmann.HardSphere
