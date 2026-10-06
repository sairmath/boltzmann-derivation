module

public import Boltzmann.HardSphere.BFKTrajectoryNormalization
public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.HardSphere.RegularTrajectory
public import Mathlib.Data.Finset.Sort

/-!
# Extraction of actual finite collision paths

The raw trajectory bridge uses Definition 3.7 admissibility and the existing
exact free-flight law. Affine open pieces extend to their endpoints by
position continuity and incoming velocity left continuity. Their outgoing
right limits then identify the next piece's velocity with the actual pair
collision update.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

open Filter
open scoped NNReal Topology

/-- Actual raw positions, assembled in the Euclidean configuration norm. -/
def rawPositionVector {d N : ℕ} (γ : RawTrajectory d N) (t : ℝ≥0) : Configuration N d :=
  WithLp.toLp 2 (fun i => trajectoryPosition γ i t)

/-- Actual raw velocities, assembled in the Euclidean configuration norm. -/
def rawVelocityVector {d N : ℕ} (γ : RawTrajectory d N) (t : ℝ≥0) : Configuration N d :=
  WithLp.toLp 2 (fun i => trajectoryVelocity γ i t)

private theorem particle_freeFlight_endpoint_data {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (hγ : AdmissibleTrajectory ε γ)
    (i : Fin N) {a b : ℝ≥0} (hab : a < b)
    (hflight : ParticleFreeFlightOn γ i (Set.Ioo a b)) :
    trajectoryPosition γ i b = trajectoryPosition γ i a +
      ((b : ℝ) - a) • trajectoryVelocity γ i b ∧
      HasOutgoingVelocityAt γ i a (trajectoryVelocity γ i b) := by
  obtain ⟨x₀, v, hx, hv⟩ := hflight
  have hclosed : Set.EqOn (trajectoryPosition γ i)
      (fun t : ℝ≥0 => x₀ + (t : ℝ) • v) (Set.Icc a b) := by
    have hc := hx.closure (hγ.positionContinuous i)
      (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
    simpa only [closure_Ioo hab.ne] using hc
  have hvb : trajectoryVelocity γ i b = v := by
    apply ((hγ.velocityLeftContinuous i b).mono
      (show Set.Ioo a b ⊆ Set.Iic b from fun _ h => h.2.le)).eq_const_of_mem_closure
    · rw [closure_Ioo hab.ne]
      exact ⟨hab.le, le_rfl⟩
    · exact hv
  constructor
  · rw [hclosed ⟨hab.le, le_rfl⟩, hclosed ⟨le_rfl, hab.le⟩, hvb]
    module
  · rw [hvb]
    have heq : trajectoryVelocity γ i =ᶠ[𝓝[Set.Ioo a b] a] fun _ => v :=
      Filter.eventually_of_mem self_mem_nhdsWithin hv
    have ht : Tendsto (trajectoryVelocity γ i) (𝓝[Set.Ioo a b] a) (𝓝 v) :=
      tendsto_const_nhds.congr' heq.symm
    simpa only [HasOutgoingVelocityAt, nhdsWithin_Ioo_eq_nhdsGT hab] using ht

/-- Actual positions across a collision-free gap obey the closed-endpoint
flight formula with the incoming velocity at the right endpoint. -/
theorem rawPositionVector_gap_flight {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (hγ : AdmissibleTrajectory ε γ)
    (hfree : FreeFlightTrajectory ε γ) {a b : ℝ≥0}
    (hgap : CollisionFreeInterval ε γ a b) :
    rawPositionVector γ b = rawPositionVector γ a +
      ((b : ℝ) - a) • rawVelocityVector γ b := by
  apply PiLp.ext
  intro i
  exact (particle_freeFlight_endpoint_data hγ i hgap.1 (hfree i (hgap.particle i))).1

/-- The right limit at the left endpoint of a collision-free gap is the
incoming velocity at its right endpoint. -/
theorem hasOutgoingVelocityAt_next_gap {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (hγ : AdmissibleTrajectory ε γ)
    (hfree : FreeFlightTrajectory ε γ) {a b : ℝ≥0}
    (hgap : CollisionFreeInterval ε γ a b) (i : Fin N) :
    HasOutgoingVelocityAt γ i a (trajectoryVelocity γ i b) :=
  (particle_freeFlight_endpoint_data hγ i hgap.1 (hfree i (hgap.particle i))).2

/-- At successive collision times, equality of the genuine outgoing right
limits identifies the entire next velocity vector with the pair update.
All nonparticipating particles are handled by actual velocity continuity. -/
theorem rawVelocityVector_next_eq_collision {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (hγ : AdmissibleTrajectory ε γ)
    (hfree : FreeFlightTrajectory ε γ) {a b : ℝ≥0}
    (hgap : CollisionFreeInterval ε γ a b)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (hc : CollisionAtPair ε γ a i j ω) :
    rawVelocityVector γ b = configurationCollision i j ω (rawVelocityVector γ a) := by
  apply PiLp.ext
  intro k
  have hn := hasOutgoingVelocityAt_next_gap hγ hfree hgap k
  by_cases hki : k = i
  · subst k
    have he := tendsto_nhds_unique hn hc.hasOutgoingVelocity_first
    simpa [configurationCollision, rawVelocityVector, trajectoryVelocity] using he
  · by_cases hkj : k = j
    · subst k
      have he := tendsto_nhds_unique hn hc.swap.hasOutgoingVelocity_first
      simpa [configurationCollision, rawVelocityVector, trajectoryVelocity,
        hki, postVelocity_swap_neg] using he
    · have hkcont : VelocityContinuousAt γ k a := by
        by_contra h
        exact ((hc.discontinuities.only k).mp h).elim hki hkj
      have he := tendsto_nhds_unique hn hkcont.continuousWithinAt
      simpa [configurationCollision, rawVelocityVector, hki, hkj] using he

/-- Every counted Definition 3.7 collision produces an actual nontrivial
configuration update. Its coefficient cannot vanish by incoming left
continuity and the genuine outgoing limit. -/
theorem raw_collision_update_ne {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (hγ : AdmissibleTrajectory ε γ) {t : ℝ≥0} {i j : Fin N}
    {ω : Boltzmann.Velocity d} (hc : CollisionAtPair ε γ t i j ω) :
    configurationCollision i j ω (rawVelocityVector γ t) ≠ rawVelocityVector γ t := by
  intro he
  have hf := congrArg (fun v : Configuration N d => v i) he
  have hp : postVelocity (trajectoryVelocity γ i t) (trajectoryVelocity γ j t) ω =
      trajectoryVelocity γ i t := by
    simpa [configurationCollision, rawVelocityVector] using hf
  have hz : collisionCoefficient (trajectoryVelocity γ i t) (trajectoryVelocity γ j t) ω • ω = 0 :=
    sub_eq_self.mp hp
  rcases smul_eq_zero.mp hz with hzero | hnormal
  · exact collisionCoefficient_ne_zero_of_collisionAtPair hγ hc hzero
  · have := hc.precollisional.2.1.2
    simp [hnormal] at this

private theorem assemble_physical_collision_chain {N d : ℕ} {ε : ℝ}
    (n : ℕ) (hn : 0 < n) (X V : ℕ → Configuration N d)
    (first second : ℕ → Fin N) (normal : ℕ → Boltzmann.Velocity d) (gap : ℕ → ℝ)
    (hgap : ∀ k, k + 1 < n → 0 < gap k)
    (hflight : ∀ k, k + 1 < n → X (k + 1) = X k + gap k • V (k + 1))
    (hvelocity : ∀ k, k + 1 < n → V (k + 1) =
      configurationCollision (first k) (second k) (normal k) (V k))
    (hdistinct : ∀ k < n, first k ≠ second k)
    (hnormal : ∀ k < n, ‖normal k‖ = 1)
    (hcontact : ∀ k < n, X k (first k) - X k (second k) = ε • normal k)
    (hincoming : ∀ k < n,
      collisionCoefficient (V k (first k)) (V k (second k)) (normal k) ≤ 0)
    (hchange : ∀ k < n,
      configurationCollision (first k) (second k) (normal k) (V k) ≠ V k) :
    ∃ p : PhysicalFiniteTrajectory N d ε, p.collisionCount = n ∧
      ∀ k < n, p.position (k + 1) = X k ∧ p.velocity k = V k ∧
        p.first k = first k ∧ p.second k = second k ∧ p.normal k = normal k := by
  let out : ℕ → Configuration N d := fun k =>
    configurationCollision (first k) (second k) (normal k) (V k)
  let position : ℕ → Configuration N d
    | 0 => X 0 - V 0
    | k + 1 => if k < n then X k else X (n - 1) + out (n - 1)
  let velocity : ℕ → Configuration N d := fun k => if k < n then V k else out (n - 1)
  let duration : ℕ → ℝ := fun k => if k = 0 then 1 else if k < n then gap (k - 1) else 1
  have hpos (k : ℕ) (hk : k < n) : position (k + 1) = X k := by simp [position, hk]
  have hvel (k : ℕ) (hk : k < n) : velocity k = V k := by simp [velocity, hk]
  have hlast : velocity n = out (n - 1) := by simp [velocity]
  have hnext (k : ℕ) (hk : k < n) : velocity (k + 1) = out k := by
    by_cases hk1 : k + 1 < n
    · rw [hvel _ hk1]
      exact hvelocity k hk1
    · have hkn : k + 1 = n := by omega
      have hkpred : k = n - 1 := by omega
      rw [hkn, hlast, hkpred]
  have hdur (k : ℕ) (hk : k ≤ n) : 0 < duration k := by
    by_cases hk0 : k = 0
    · simp [duration, hk0]
    · by_cases hkn : k < n
      · simp only [duration, ite_eq_right hk0, ite_eq_left hkn]
        exact hgap (k - 1) (by omega)
      · simp [duration, hk0, hkn]
  have hstep (k : ℕ) (hk : k ≤ n) :
      position (k + 1) = position k + duration k • velocity k := by
    by_cases hk0 : k = 0
    · subst k
      rw [hpos 0 hn, hvel 0 hn]
      simp [position, duration]
    · by_cases hkn : k < n
      · have hkpred : k - 1 < n := by omega
        have hksucc : k - 1 + 1 = k := by omega
        have hpk : position k = X (k - 1) := by
          rw [← hksucc]
          exact hpos (k - 1) hkpred
        rw [hpos k hkn, hpk, hvel k hkn]
        simp only [duration, ite_eq_right hk0, ite_eq_left hkn]
        simpa only [hksucc] using hflight (k - 1) (by omega)
      · have he : k = n := by omega
        subst k
        have hnprev : n - 1 < n := by omega
        have hnsucc : n - 1 + 1 = n := by omega
        have hpn : position n = X (n - 1) := by
          rw [← hnsucc]
          exact hpos (n - 1) hnprev
        rw [hpn, hlast]
        simp [position, duration, Nat.ne_of_gt hn]
  let p : PhysicalFiniteTrajectory N d ε := {
    collisionCount := n
    position := position
    velocity := velocity
    flightDuration := duration
    first := first
    second := second
    normal := normal
    flightDuration_pos := hdur
    flight := hstep
    distinct := hdistinct
    normal_unit := hnormal
    contact := fun k hk => by rw [hpos k hk]; exact hcontact k hk
    incoming := fun k hk => by rw [hvel k hk]; exact hincoming k hk
    collision := fun k hk => by rw [hvel k hk, hnext k hk]
    collision_changes := fun k hk => by rw [hvel k hk, hnext k hk]; exact hchange k hk }
  exact ⟨p, rfl, fun k hk => ⟨hpos k hk, hvel k hk, rfl, rfl, rfl⟩⟩

/-- A nonempty finite horizon of an existing admissible exact free-flight
trajectory yields an actual physical finite path with exactly the same
collision count. Every collision vertex, incoming velocity, ordered pair,
and normal is realized at the corresponding increasing raw collision time.

The first and last extra edges are affine extensions of the first incoming
and last outgoing velocities. Thus a collision at time zero is retained. -/
theorem exists_physicalFiniteTrajectory_of_regular {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} (regular : RegularTrajectoryOn ε γ T)
    (hfree : FreeFlightTrajectory ε γ) (hn : 0 < regular.collisionTimeFinset.card) :
    ∃ p : PhysicalFiniteTrajectory N d ε,
      p.collisionCount = regular.collisionCount ∧
      ∀ k : Fin regular.collisionTimeFinset.card,
        let t := regular.collisionTimeFinset.orderEmbOfFin rfl k
        p.position (k.val + 1) = rawPositionVector γ t ∧
        p.velocity k = rawVelocityVector γ t ∧
        CollisionAtPair ε γ t (p.first k) (p.second k) (p.normal k) := by
  classical
  let s := regular.collisionTimeFinset
  let e : Fin s.card ↪o ℝ≥0 := s.orderEmbOfFin rfl
  let event : ℕ → ℝ≥0 := fun k => if hk : k < s.card then e ⟨k, hk⟩ else e ⟨0, hn⟩
  have hevent (k : ℕ) (hk : k < s.card) : event k = e ⟨k, hk⟩ := by simp [event, hk]
  have hmem (k : ℕ) : event k ∈ regular.collisionTimeFinset := by
    by_cases hk : k < s.card
    · rw [hevent k hk]
      exact s.orderEmbOfFin_mem rfl ⟨k, hk⟩
    · simp only [event, dite_eq_right hk]
      exact s.orderEmbOfFin_mem rfl ⟨0, hn⟩
  have hcol (k : ℕ) : CollisionAt ε γ (event k) :=
    (regular.mem_collisionTimeFinset.mp (hmem k)).1
  choose first second normal collision using hcol
  have hgap (k : ℕ) (hk : k + 1 < s.card) :
      CollisionFreeInterval ε γ (event k) (event (k + 1)) := by
    have hk0 : k < s.card := by omega
    have hlt : event k < event (k + 1) := by
      rw [hevent k hk0, hevent (k + 1) hk]
      exact e.strictMono (show (⟨k, hk0⟩ : Fin s.card) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
    refine ⟨hlt, Set.disjoint_left.mpr ?_⟩
    intro t ht hct
    have htT : t ≤ T := ht.2.le.trans (regular.mem_collisionTimeFinset.mp (hmem (k + 1))).2
    have hts : t ∈ s := regular.mem_collisionTimeFinset.mpr ⟨hct, htT⟩
    have htrange : t ∈ Set.range e := by
      rw [show Set.range e = (s : Set ℝ≥0) from s.range_orderEmbOfFin rfl]
      exact hts
    obtain ⟨r, hr⟩ := htrange
    have hleft : (⟨k, hk0⟩ : Fin s.card) < r := by
      apply e.lt_iff_lt.mp
      rw [hr, ← hevent k hk0]
      exact ht.1
    have hright : r < (⟨k + 1, hk⟩ : Fin s.card) := by
      apply e.lt_iff_lt.mp
      rw [hr, ← hevent (k + 1) hk]
      exact ht.2
    have : k < r.val := hleft
    have : r.val < k + 1 := hright
    omega
  obtain ⟨p, hpcount, hpdata⟩ := assemble_physical_collision_chain s.card hn
    (fun k => rawPositionVector γ (event k)) (fun k => rawVelocityVector γ (event k))
    first second normal (fun k => (event (k + 1) : ℝ) - event k)
    (fun k hk => sub_pos.mpr (by exact_mod_cast (hgap k hk).1))
    (fun k hk => rawPositionVector_gap_flight regular.admissible hfree (hgap k hk))
    (fun k hk => rawVelocityVector_next_eq_collision regular.admissible hfree (hgap k hk) (collision k))
    (fun k _ => (collision k).precollisional.1)
    (fun k _ => (collision k).precollisional.2.1.2)
    (fun k _ => (collision k).precollisional.2.1.1)
    (fun k _ => (collision k).precollisional.2.2)
    (fun k _ => raw_collision_update_ne regular.admissible (collision k))
  refine ⟨p, hpcount.trans regular.collisionCount_eq_card.symm, ?_⟩
  intro k
  obtain ⟨hposition, hvelocity, hfirst, hsecond, hnormal⟩ := hpdata k k.isLt
  have htime : event k = e k := hevent k k.isLt
  refine ⟨?_, ?_, ?_⟩
  · simpa only [htime] using hposition
  · simpa only [htime] using hvelocity
  · rw [hfirst, hsecond, hnormal]
    simpa only [htime] using collision k

end Boltzmann.HardSphere.BFK
