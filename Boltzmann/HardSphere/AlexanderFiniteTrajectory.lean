module

public import Boltzmann.HardSphere.BFKTrajectoryNormalization
public import Boltzmann.HardSphere.FreeFlight
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Actual trajectories reconstructed from finite physical collision data

Positions are finite sums of continuous affine ramps. Velocities are the
corresponding finite sums of strict steps, so the value at a collision is
the incoming value. After the last collision the same formula continues
by straight free flight, without a further terminal event.

This constructor does not assert a governing collision/overlap rule or
existence of the finite physical data. Those are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

open Filter
open scoped NNReal BigOperators

variable {N d : ℕ} {ε : ℝ}

/-- Cumulative physical flight time. Only indices at most the collision
count plus one are used; their durations are positive certificate fields. -/
def knotTime (p : PhysicalFiniteTrajectory N d ε) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, p.flightDuration k

private theorem knotTime_zero (p : PhysicalFiniteTrajectory N d ε) : p.knotTime 0 = 0 := by
  simp [knotTime]

private theorem knotTime_succ (p : PhysicalFiniteTrajectory N d ε) (m : ℕ) :
    p.knotTime (m + 1) = p.knotTime m + p.flightDuration m := by
  simp [knotTime, Finset.sum_range_succ]

private theorem knotTime_mono (p : PhysicalFiniteTrajectory N d ε)
    {a b : ℕ} (hb : b ≤ p.collisionCount + 1) (hab : a ≤ b) :
    p.knotTime a ≤ p.knotTime b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro k hk _
  exact (p.flightDuration_pos k (by have := Finset.mem_range.mp hk; omega)).le

/-- The actual cumulative times are strictly ordered; no zero-duration
flight or coincident consecutive event has been discarded. -/
theorem knotTime_lt (p : PhysicalFiniteTrajectory N d ε)
    {a b : ℕ} (hb : b ≤ p.collisionCount + 1) (hab : a < b) :
    p.knotTime a < p.knotTime b := by
  have hstep : p.knotTime a < p.knotTime (a + 1) := by
    rw [knotTime_succ]
    exact lt_add_of_pos_right _ (p.flightDuration_pos a (by omega))
  exact hstep.trans_le (knotTime_mono p hb (by omega))

/-- The nonnegative time of the `k`th actual collision. -/
def eventTime (p : PhysicalFiniteTrajectory N d ε) (k : Fin p.collisionCount) : ℝ≥0 :=
  ⟨p.knotTime (k + 1), by
    have hp := p.knotTime_lt (a := 0) (b := k + 1) (by omega) (by omega)
    simpa [knotTime_zero] using hp.le⟩

/-- Every actual collision is strictly later than the initial time. -/
theorem eventTime_pos (p : PhysicalFiniteTrajectory N d ε) (k : Fin p.collisionCount) :
    0 < p.eventTime k := by
  change 0 < p.knotTime (k + 1)
  simpa [knotTime_zero] using p.knotTime_lt (a := 0) (b := k + 1) (by omega) (by omega)

/-- Event indices and physical time have exactly the same strict order. -/
theorem eventTime_strictMono (p : PhysicalFiniteTrajectory N d ε) :
    StrictMono p.eventTime := by
  intro a b hab
  change p.knotTime (a + 1) < p.knotTime (b + 1)
  exact p.knotTime_lt (by omega) (by simpa using hab)

private def jump (p : PhysicalFiniteTrajectory N d ε) (k : ℕ) (i : Fin N) :
    Boltzmann.Velocity d := p.velocity (k + 1) i - p.velocity k i

private def step (τ t : ℝ≥0) (w : Boltzmann.Velocity d) : Boltzmann.Velocity d :=
  if τ < t then w else 0

/-- Finite ramp/step reconstruction, with incoming values at the event
itself and an unrestricted straight tail after the final event. -/
def rawTrajectory (p : PhysicalFiniteTrajectory N d ε) : RawTrajectory d N :=
  fun t i =>
    (p.position 0 i + (t : ℝ) • p.velocity 0 i +
       ∑ k : Fin p.collisionCount,
         max 0 ((t : ℝ) - (p.eventTime k : ℝ)) • jump p k i,
     p.velocity 0 i + ∑ k : Fin p.collisionCount, step (p.eventTime k) t (jump p k i))

private theorem sum_prefix {V : Type*} [AddCommMonoid V]
    (f : ℕ → V) {m n : ℕ} (hm : m ≤ n) :
    (∑ k : Fin n, if (k : ℕ) < m then f k else 0) = ∑ k ∈ Finset.range m, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then f k else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem sum_jump (p : PhysicalFiniteTrajectory N d ε) (m : ℕ) (i : Fin N) :
    (∑ k ∈ Finset.range m, jump p k i) = p.velocity m i - p.velocity 0 i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, jump]; abel

private theorem position_knot_formula (p : PhysicalFiniteTrajectory N d ε)
    (m : ℕ) (hm : m ≤ p.collisionCount + 1) (i : Fin N) :
    p.position m i = p.position 0 i + p.knotTime m • p.velocity 0 i +
      ∑ k ∈ Finset.range m, (p.knotTime m - p.knotTime (k + 1)) • jump p k i := by
  induction m with
  | zero => simp [knotTime_zero]
  | succ m ih =>
      have hsum :
          (∑ k ∈ Finset.range m,
            (p.knotTime (m + 1) - p.knotTime (k + 1)) • jump p k i) =
          (∑ k ∈ Finset.range m,
            (p.knotTime m - p.knotTime (k + 1)) • jump p k i) +
            p.flightDuration m • (∑ k ∈ Finset.range m, jump p k i) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [knotTime_succ]
        module
      rw [Finset.sum_range_succ, sub_self, zero_smul, add_zero, hsum, sum_jump,
        p.flight m (by omega), PiLp.add_apply, PiLp.smul_apply, ih (by omega), knotTime_succ]
      module

private theorem ramp_sum_at_knot (p : PhysicalFiniteTrajectory N d ε)
    (m : ℕ) (hm : m ≤ p.collisionCount) (i : Fin N) :
    (∑ k : Fin p.collisionCount,
      max 0 (p.knotTime m - (p.eventTime k : ℝ)) • jump p k i) =
    ∑ k ∈ Finset.range m, (p.knotTime m - p.knotTime (k + 1)) • jump p k i := by
  rw [← sum_prefix (fun k => (p.knotTime m - p.knotTime (k + 1)) • jump p k i) hm]
  apply Finset.sum_congr rfl
  intro k _
  change max 0 (p.knotTime m - p.knotTime (k + 1)) • jump p k i = _
  by_cases hk : (k : ℕ) < m
  · rw [ite_eq_left hk, max_eq_right]
    exact sub_nonneg.mpr (knotTime_mono p (by omega) (by omega))
  · rw [ite_eq_right hk, max_eq_left, zero_smul]
    exact sub_nonpos.mpr (knotTime_mono p (by omega) (by omega))

/-- Exact initial phase data, with no spurious collision at time zero. -/
theorem rawTrajectory_zero (p : PhysicalFiniteTrajectory N d ε) (i : Fin N) :
    p.rawTrajectory 0 i = (p.position 0 i, p.velocity 0 i) := by
  have hstep : ∀ k : Fin p.collisionCount, step (p.eventTime k) 0 (jump p k i) = 0 := by
    intro k
    simp [step]
  simp [rawTrajectory, hstep]

/-- At an event the position is the collision vertex, while the velocity
is exactly the incoming velocity of its preceding physical flight. -/
theorem rawTrajectory_at_event (p : PhysicalFiniteTrajectory N d ε)
    (k : Fin p.collisionCount) (i : Fin N) :
    p.rawTrajectory (p.eventTime k) i = (p.position (k + 1) i, p.velocity k i) := by
  apply Prod.ext
  · change p.position 0 i + p.knotTime (k + 1) • p.velocity 0 i +
      (∑ l : Fin p.collisionCount,
        max 0 (p.knotTime (k + 1) - (p.eventTime l : ℝ)) • jump p l i) = _
    rw [ramp_sum_at_knot p (k + 1) (by omega) i]
    exact (position_knot_formula p (k + 1) (by omega) i).symm
  · change p.velocity 0 i + (∑ l : Fin p.collisionCount,
      step (p.eventTime l) (p.eventTime k) (jump p l i)) = _
    have hsum : (∑ l : Fin p.collisionCount,
        step (p.eventTime l) (p.eventTime k) (jump p l i)) =
        ∑ l ∈ Finset.range k, jump p l i := by
      rw [← sum_prefix (fun l => jump p l i) (by omega : (k : ℕ) ≤ p.collisionCount)]
      apply Finset.sum_congr rfl
      intro l _
      simp only [step, p.eventTime_strictMono.lt_iff_lt]
      rfl
    rw [hsum, sum_jump]
    abel

private theorem step_continuousAt {τ t : ℝ≥0} (w : Boltzmann.Velocity d) (hne : t ≠ τ) :
    ContinuousAt (fun s => step τ s w) t := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hc : ContinuousAt (fun _ : ℝ≥0 => (0 : Boltzmann.Velocity d)) t := continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with s hs
    simp only [step, ite_eq_right (not_lt.mpr (le_of_lt (Set.mem_Iio.mp hs)))]
  · have hc : ContinuousAt (fun _ : ℝ≥0 => w) t := continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp only [step, ite_eq_left (Set.mem_Ioi.mp hs)]

private theorem step_leftContinuous (τ t : ℝ≥0) (w : Boltzmann.Velocity d) :
    ContinuousWithinAt (fun s => step τ s w) (Set.Iic t) t := by
  by_cases h : τ < t
  · exact (step_continuousAt w (ne_of_gt h)).continuousWithinAt
  · have hc : ContinuousWithinAt (fun _ : ℝ≥0 => (0 : Boltzmann.Velocity d)) (Set.Iic t) t :=
      continuousWithinAt_const
    apply hc.congr
    · intro s hs
      simp only [step, ite_eq_right (not_lt.mpr (le_trans (Set.mem_Iic.mp hs) (le_of_not_gt h)))]
    · simp only [step, ite_eq_right h]

/-- Continuous positions follow directly from the actual finite affine
ramps; no continuity certificate is assumed. -/
theorem rawTrajectory_positionContinuous (p : PhysicalFiniteTrajectory N d ε) (i : Fin N) :
    Continuous (trajectoryPosition p.rawTrajectory i) := by
  change Continuous (fun t : ℝ≥0 => p.position 0 i + (t : ℝ) • p.velocity 0 i +
    ∑ k : Fin p.collisionCount, max 0 ((t : ℝ) - (p.eventTime k : ℝ)) • jump p k i)
  fun_prop

/-- Every velocity is left-continuous, including at actual collisions. -/
theorem rawTrajectory_velocityLeftContinuous (p : PhysicalFiniteTrajectory N d ε)
    (i : Fin N) (t : ℝ≥0) : VelocityLeftContinuousAt p.rawTrajectory i t := by
  change ContinuousWithinAt (fun s => p.velocity 0 i +
    ∑ k : Fin p.collisionCount, step (p.eventTime k) s (jump p k i)) (Set.Iic t) t
  exact continuousWithinAt_const.add (tendsto_finsetSum _ fun k _ =>
    step_leftContinuous (p.eventTime k) t (jump p k i))

private theorem step_rightLimit (τ t : ℝ≥0) (w : Boltzmann.Velocity d) :
    Tendsto (fun s => step τ s w) (nhdsWithin t (Set.Ioi t))
      (nhds (if τ ≤ t then w else 0)) := by
  by_cases h : τ ≤ t
  · rw [ite_eq_left h]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [step, ite_eq_left (lt_of_le_of_lt h (Set.mem_Ioi.mp hs))]
  · rw [ite_eq_right h]
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))] with s hs
    simp only [step, ite_eq_right (not_lt.mpr (le_of_lt (Set.mem_Iio.mp hs)))]

/-- The right velocity limit at each physical collision is exactly the
outgoing velocity produced by that event's actual pair update. -/
theorem rawTrajectory_outgoingVelocity (p : PhysicalFiniteTrajectory N d ε)
    (k : Fin p.collisionCount) (i : Fin N) :
    HasOutgoingVelocityAt p.rawTrajectory i (p.eventTime k) (p.velocity (k + 1) i) := by
  have hsum : (∑ l : Fin p.collisionCount,
      if p.eventTime l ≤ p.eventTime k then jump p l i else 0) =
      p.velocity (k + 1) i - p.velocity 0 i := by
    rw [← sum_jump p (k + 1) i,
      ← sum_prefix (fun l => jump p l i) (by omega : (k : ℕ) + 1 ≤ p.collisionCount)]
    apply Finset.sum_congr rfl
    intro l _
    have hiff : p.eventTime l ≤ p.eventTime k ↔ (l : ℕ) < k + 1 := by
      rw [p.eventTime_strictMono.le_iff_le]
      exact Nat.lt_succ_iff.symm
    simp only [hiff]
  have hconst : Tendsto (fun _ : ℝ≥0 => p.velocity 0 i)
      (nhdsWithin (p.eventTime k) (Set.Ioi (p.eventTime k))) (nhds (p.velocity 0 i)) :=
    tendsto_const_nhds
  have hv := hconst.add (tendsto_finsetSum Finset.univ
    (fun l _ => step_rightLimit (p.eventTime l) (p.eventTime k) (jump p l i)))
  have he : p.velocity 0 i + (p.velocity (k + 1) i - p.velocity 0 i) =
      p.velocity (k + 1) i := by abel
  rw [hsum, he] at hv
  exact hv

private theorem velocityContinuous_of_jumps_zero (p : PhysicalFiniteTrajectory N d ε)
    (i : Fin N) (t : ℝ≥0) (hzero : ∀ k, p.eventTime k = t → jump p k i = 0) :
    VelocityContinuousAt p.rawTrajectory i t := by
  change ContinuousAt (fun s => p.velocity 0 i +
    ∑ k : Fin p.collisionCount, step (p.eventTime k) s (jump p k i)) t
  apply continuousAt_const.add
  apply tendsto_finsetSum
  intro k _
  by_cases hk : p.eventTime k = t
  · simp only [hzero k hk, step, ite_self]
    exact continuousAt_const
  · exact step_continuousAt _ (Ne.symm hk)

private theorem velocityDiscontinuous_event_iff (p : PhysicalFiniteTrajectory N d ε)
    (k : Fin p.collisionCount) (i : Fin N) :
    VelocityDiscontinuousAt p.rawTrajectory i (p.eventTime k) ↔ jump p k i ≠ 0 := by
  constructor
  · intro h hn
    apply h
    apply velocityContinuous_of_jumps_zero p i (p.eventTime k)
    intro l hl
    have he := p.eventTime_strictMono.injective hl
    simpa only [he] using hn
  · intro h hc
    have hin := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (p.eventTime k)))
    have hout := p.rawTrajectory_outgoingVelocity k i
    have he := tendsto_nhds_unique hin hout
    change (p.rawTrajectory (p.eventTime k) i).2 = p.velocity (k + 1) i at he
    rw [p.rawTrajectory_at_event k i] at he
    exact h (sub_eq_zero.mpr he.symm)

private theorem collision_coefficient_ne_zero (p : PhysicalFiniteTrajectory N d ε)
    (k : Fin p.collisionCount) :
    collisionCoefficient (p.velocity k (p.first k)) (p.velocity k (p.second k))
      (p.normal k) ≠ 0 := by
  intro hz
  apply p.collision_changes k k.isLt
  rw [p.collision k k.isLt]
  apply PiLp.ext
  intro i
  simp only [configurationCollision, PiLp.toLp_apply, postVelocity, postPartnerVelocity,
    hz, zero_smul, sub_zero, add_zero]
  split_ifs with hi hj <;> simp_all

private theorem jump_ne_zero_iff (p : PhysicalFiniteTrajectory N d ε)
    (k : Fin p.collisionCount) (i : Fin N) :
    jump p k i ≠ 0 ↔ i = p.first k ∨ i = p.second k := by
  have hij := p.distinct k k.isLt
  have hω : p.normal k ≠ 0 := by
    intro hz
    have := p.normal_unit k k.isLt
    simp [hz] at this
  have hsmul : collisionCoefficient (p.velocity k (p.first k))
      (p.velocity k (p.second k)) (p.normal k) • p.normal k ≠ 0 :=
    smul_ne_zero (collision_coefficient_ne_zero p k) hω
  unfold jump
  rw [p.collision k k.isLt]
  by_cases hi : i = p.first k
  · subst i
    simp [configurationCollision, postVelocity, hsmul]
  · by_cases hj : i = p.second k
    · subst i
      simp [configurationCollision, hij.symm, postPartnerVelocity, hsmul]
    · simp [configurationCollision, hi, hj]

/-- The only velocity jumps at an event are the two physical colliding
particles; nontriviality is proved from the actual reflection update. -/
theorem rawTrajectory_exactlyDiscontinuousPair (p : PhysicalFiniteTrajectory N d ε)
    (k : Fin p.collisionCount) :
    ExactlyDiscontinuousPairAt p.rawTrajectory (p.eventTime k) (p.first k) (p.second k) where
  distinct := p.distinct k k.isLt
  first := (velocityDiscontinuous_event_iff p k _).mpr
    ((jump_ne_zero_iff p k _).mpr (Or.inl rfl))
  second := (velocityDiscontinuous_event_iff p k _).mpr
    ((jump_ne_zero_iff p k _).mpr (Or.inr rfl))
  only i := (velocityDiscontinuous_event_iff p k i).trans (jump_ne_zero_iff p k i)

private theorem outgoingPhase (p : PhysicalFiniteTrajectory N d ε)
    (k : Fin p.collisionCount) (i : Fin N) :
    Tendsto (fun s => p.rawTrajectory s i) (nhdsWithin (p.eventTime k) (Set.Ioi (p.eventTime k)))
      (nhds (p.position (k + 1) i, p.velocity (k + 1) i)) := by
  have hx := ((p.rawTrajectory_positionContinuous i).continuousAt
    (x := p.eventTime k)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (p.eventTime k)))
  have hv := p.rawTrajectory_outgoingVelocity k i
  have h := hx.prodMk_nhds hv
  change Tendsto _ _ (nhds ((p.rawTrajectory (p.eventTime k) i).1, p.velocity (k + 1) i)) at h
  rw [p.rawTrajectory_at_event k i] at h
  exact h

/-- Each scheduled event is a genuine Definition 3.7 collision, preserving
its ordered labels, oriented normal, incoming value and joint outgoing limit. -/
theorem rawTrajectory_collisionAtPair (p : PhysicalFiniteTrajectory N d ε)
    (k : Fin p.collisionCount) :
    CollisionAtPair ε p.rawTrajectory (p.eventTime k) (p.first k) (p.second k) (p.normal k) where
  precollisional := by
    refine ⟨p.distinct k k.isLt, ?_⟩
    rw [p.rawTrajectory_at_event k _, p.rawTrajectory_at_event k _]
    exact ⟨⟨p.contact k k.isLt, p.normal_unit k k.isLt⟩, p.incoming k k.isLt⟩
  discontinuities := p.rawTrajectory_exactlyDiscontinuousPair k
  outgoing := by
    have h := (outgoingPhase p k (p.first k)).prodMk_nhds
      (outgoingPhase p k (p.second k))
    change Tendsto _ _ (nhds _) at h ⊢
    rw [p.rawTrajectory_at_event k _, p.rawTrajectory_at_event k _]
    convert h using 1
    simp [phaseCollisionMap, Boltzmann.position, Boltzmann.velocity,
      p.collision k k.isLt, configurationCollision,
      (p.distinct k k.isLt).symm]

/-- The velocity discontinuity times are exactly the finite cumulative
event schedule, not merely a subset or a cardinality-equivalent surrogate. -/
theorem rawTrajectory_discontinuityTimes_eq (p : PhysicalFiniteTrajectory N d ε) :
    velocityDiscontinuityTimes p.rawTrajectory = Set.range p.eventTime := by
  ext t
  constructor
  · rintro ⟨i, hi⟩
    by_contra h
    apply hi
    apply velocityContinuous_of_jumps_zero p i t
    intro k hk
    exact False.elim (h ⟨k, hk⟩)
  · rintro ⟨k, rfl⟩
    exact ⟨p.first k, (p.rawTrajectory_exactlyDiscontinuousPair k).first⟩

/-- The genuine Definition 3.7 collision times are exactly the scheduled
physical events; the infinite terminal tail introduces none. -/
theorem rawTrajectory_collisionTimes_eq (p : PhysicalFiniteTrajectory N d ε) :
    collisionTimes ε p.rawTrajectory = Set.range p.eventTime := by
  apply Set.Subset.antisymm
  · rw [← p.rawTrajectory_discontinuityTimes_eq]
    exact collisionTimes_subset_velocityDiscontinuityTimes
  · rintro t ⟨k, rfl⟩
    exact ⟨p.first k, p.second k, p.normal k, p.rawTrajectory_collisionAtPair k⟩

private theorem freeFlight_of_interior_jumps_zero (p : PhysicalFiniteTrajectory N d ε)
    (i : Fin N) (a b : ℝ≥0)
    (hzero : ∀ k, a < p.eventTime k → p.eventTime k < b → jump p k i = 0) :
    ParticleFreeFlightOn p.rawTrajectory i (Set.Ioo a b) := by
  let w : Fin p.collisionCount → Boltzmann.Velocity d :=
    fun k => if p.eventTime k ≤ a then jump p k i else 0
  let y : Fin p.collisionCount → Boltzmann.Position d :=
    fun k => if p.eventTime k ≤ a then (p.eventTime k : ℝ) • jump p k i else 0
  have hstep : ∀ t ∈ Set.Ioo a b, ∀ k,
      step (p.eventTime k) t (jump p k i) = w k := by
    intro t ht k
    by_cases hka : p.eventTime k ≤ a
    · simp only [step, w, ite_eq_left hka, ite_eq_left (lt_of_le_of_lt hka ht.1)]
    · simp only [w, ite_eq_right hka]
      by_cases hkt : p.eventTime k < t
      · rw [hzero k (lt_of_not_ge hka) (hkt.trans ht.2)]
        simp [step]
      · simp only [step, ite_eq_right hkt]
  have hramp : ∀ t ∈ Set.Ioo a b, ∀ k,
      max 0 ((t : ℝ) - (p.eventTime k : ℝ)) • jump p k i = (t : ℝ) • w k - y k := by
    intro t ht k
    by_cases hka : p.eventTime k ≤ a
    · simp only [w, y, ite_eq_left hka]
      rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast (lt_of_le_of_lt hka ht.1).le))]
      module
    · simp only [w, y, ite_eq_right hka, smul_zero, sub_self]
      by_cases hkt : p.eventTime k < t
      · rw [hzero k (lt_of_not_ge hka) (hkt.trans ht.2), smul_zero]
      · rw [max_eq_left (sub_nonpos.mpr (by exact_mod_cast le_of_not_gt hkt)), zero_smul]
  refine ⟨p.position 0 i - ∑ k, y k, p.velocity 0 i + ∑ k, w k, ?_, ?_⟩
  · intro t ht
    change p.position 0 i + (t : ℝ) • p.velocity 0 i + _ = _
    simp_rw [hramp t ht]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    module
  · intro t ht
    change p.velocity 0 i + _ = _
    simp_rw [hstep t ht]

/-- The reconstruction satisfies the exact particle-local free-flight law,
including across collisions involving only other particle labels. -/
theorem rawTrajectory_freeFlight (p : PhysicalFiniteTrajectory N d ε) :
    FreeFlightTrajectory ε p.rawTrajectory := by
  intro i a b hab
  apply freeFlight_of_interior_jumps_zero p i a b
  intro k hka hkb
  by_contra hjump
  have hi := (jump_ne_zero_iff p k i).mp hjump
  have hc : ParticleCollisionAt ε p.rawTrajectory i (p.eventTime k) := by
    rcases hi with rfl | rfl
    · exact (p.rawTrajectory_collisionAtPair k).firstParticleCollisionAt
    · exact (p.rawTrajectory_collisionAtPair k).secondParticleCollisionAt
  exact Set.disjoint_left.mp hab.2 ⟨hka, hkb⟩ hc

/-- Actual finite physical reflection data construct an admissible global
trajectory, with incoming left continuity and an infinite straight final
tail. No trajectory-existence or regularity premise is used. -/
theorem rawTrajectory_admissible (p : PhysicalFiniteTrajectory N d ε) :
    AdmissibleTrajectory ε p.rawTrajectory where
  piecewiseAffine := p.rawTrajectory_freeFlight.piecewiseAffineParticle (by
    rw [p.rawTrajectory_collisionTimes_eq]
    exact (Set.finite_range p.eventTime).isDiscrete)
  positionContinuous := p.rawTrajectory_positionContinuous
  velocityLeftContinuous := p.rawTrajectory_velocityLeftContinuous
  discontinuityTimesDiscrete := by
    rw [p.rawTrajectory_discontinuityTimes_eq]
    exact (Set.finite_range p.eventTime).isDiscrete
  collisionLaw := by
    intro t ht
    rw [p.rawTrajectory_discontinuityTimes_eq] at ht
    rcases ht with ⟨k, rfl⟩
    exact ⟨p.first k, p.second k, p.normal k, p.rawTrajectory_collisionAtPair k⟩

/-- Positive flight durations rule out any collision at the initial time. -/
theorem rawTrajectory_no_collision_zero (p : PhysicalFiniteTrajectory N d ε) :
    ¬ CollisionAt ε p.rawTrajectory 0 := by
  intro h
  change (0 : ℝ≥0) ∈ collisionTimes ε p.rawTrajectory at h
  rw [p.rawTrajectory_collisionTimes_eq] at h
  rcases h with ⟨k, hk⟩
  exact (ne_of_gt (p.eventTime_pos k)) hk

/-- The terminal piece is actual unrestricted straight flight with the
last outgoing velocity. The strict inequality retains the incoming path
value at the last event itself. -/
theorem rawTrajectory_straightTail (p : PhysicalFiniteTrajectory N d ε)
    (t : ℝ≥0) (ht : p.knotTime p.collisionCount < (t : ℝ)) (i : Fin N) :
    p.rawTrajectory t i =
      (p.position p.collisionCount i +
        ((t : ℝ) - p.knotTime p.collisionCount) • p.velocity p.collisionCount i,
       p.velocity p.collisionCount i) := by
  have hbefore : ∀ k : Fin p.collisionCount, p.eventTime k < t := by
    intro k
    change p.knotTime (k + 1) < (t : ℝ)
    exact (knotTime_mono p (by omega) (by omega)).trans_lt ht
  have hsumjump : (∑ k : Fin p.collisionCount, jump p k i) =
      p.velocity p.collisionCount i - p.velocity 0 i := by
    rw [Fin.sum_univ_eq_sum_range (fun k => jump p k i), sum_jump]
  have hramp : (∑ k : Fin p.collisionCount,
      max 0 ((t : ℝ) - (p.eventTime k : ℝ)) • jump p k i) =
      (∑ k ∈ Finset.range p.collisionCount,
        (p.knotTime p.collisionCount - p.knotTime (k + 1)) • jump p k i) +
      ((t : ℝ) - p.knotTime p.collisionCount) •
        (p.velocity p.collisionCount i - p.velocity 0 i) := by
    rw [← hsumjump, Finset.smul_sum,
      ← Fin.sum_univ_eq_sum_range (fun k =>
        (p.knotTime p.collisionCount - p.knotTime (k + 1)) • jump p k i),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast (hbefore k).le))]
    change ((t : ℝ) - p.knotTime (k + 1)) • jump p k i = _
    module
  apply Prod.ext
  · change p.position 0 i + (t : ℝ) • p.velocity 0 i + _ = _
    rw [hramp, position_knot_formula p p.collisionCount (by omega) i]
    module
  · change p.velocity 0 i + (∑ k : Fin p.collisionCount,
      step (p.eventTime k) t (jump p k i)) = _
    simp only [step, ite_eq_left (hbefore _)]
    rw [hsumjump]
    abel

/-- Exact physical phase on every free-flight piece. The left endpoint is
strict except for the initial piece, while the right endpoint is closed:
the value at the next event is its incoming velocity. The final piece has
no upper time bound. -/
theorem rawTrajectory_on_piece (p : PhysicalFiniteTrajectory N d ε)
    (m : ℕ) (hm : m ≤ p.collisionCount) (t : ℝ≥0)
    (left : m = 0 ∨ p.knotTime m < (t : ℝ))
    (right : m = p.collisionCount ∨ (t : ℝ) ≤ p.knotTime (m + 1))
    (i : Fin N) :
    p.rawTrajectory t i =
      (p.position m i + ((t : ℝ) - p.knotTime m) • p.velocity m i,
       p.velocity m i) := by
  have hequiv (k : Fin p.collisionCount) : p.eventTime k < t ↔ (k : ℕ) < m := by
    constructor
    · intro hkt
      by_contra hkm
      have hmn : m < p.collisionCount := by omega
      have hright : (t : ℝ) ≤ p.knotTime (m + 1) :=
        right.resolve_left (ne_of_lt hmn)
      have hmono : p.knotTime (m + 1) ≤ p.knotTime (k + 1) :=
        knotTime_mono p (by omega) (by omega)
      change p.knotTime (k + 1) < (t : ℝ) at hkt
      exact (not_lt_of_ge (hright.trans hmono)) hkt
    · intro hkm
      have hleft : p.knotTime m < (t : ℝ) :=
        left.resolve_left (by omega)
      have hmono : p.knotTime (k + 1) ≤ p.knotTime m :=
        knotTime_mono p (by omega) (by omega)
      exact hmono.trans_lt hleft
  have hramp : (∑ k : Fin p.collisionCount,
      max 0 ((t : ℝ) - (p.eventTime k : ℝ)) • jump p k i) =
      ∑ k ∈ Finset.range m, ((t : ℝ) - p.knotTime (k + 1)) • jump p k i := by
    rw [← sum_prefix (fun k => ((t : ℝ) - p.knotTime (k + 1)) • jump p k i) hm]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hkm : (k : ℕ) < m
    · rw [ite_eq_left hkm, max_eq_right (sub_nonneg.mpr
        (show (p.eventTime k : ℝ) ≤ (t : ℝ) from ((hequiv k).mpr hkm).le))]
      rfl
    · rw [ite_eq_right hkm, max_eq_left, zero_smul]
      exact sub_nonpos.mpr (by exact_mod_cast le_of_not_gt (fun h => hkm ((hequiv k).mp h)))
  have hsplit : (∑ k ∈ Finset.range m, ((t : ℝ) - p.knotTime (k + 1)) • jump p k i) =
      (∑ k ∈ Finset.range m, (p.knotTime m - p.knotTime (k + 1)) • jump p k i) +
        ((t : ℝ) - p.knotTime m) • (p.velocity m i - p.velocity 0 i) := by
    rw [← sum_jump p m i, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    module
  apply Prod.ext
  · change p.position 0 i + (t : ℝ) • p.velocity 0 i + _ = _
    rw [hramp, hsplit, position_knot_formula p m (by omega) i]
    module
  · change p.velocity 0 i + (∑ k : Fin p.collisionCount,
      step (p.eventTime k) t (jump p k i)) = _
    have hstep (k : Fin p.collisionCount) : step (p.eventTime k) t (jump p k i) =
        if (k : ℕ) < m then jump p k i else 0 := by
      simp only [step, hequiv k]
    simp_rw [hstep]
    rw [sum_prefix (fun k => jump p k i) hm, sum_jump]
    abel

end Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory
