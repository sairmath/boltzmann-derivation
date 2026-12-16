module

public import Boltzmann.HardSphere.AlexanderFiniteTrajectory
public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.HardSphere.RegularTrajectory
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pointwise equations for actual finite-history reconstruction

The exact finite ramp/step trajectory satisfies the printed pointwise
free-flight equation whenever the selected particle does not collide.
The proof differentiates the genuine formula within nonnegative real time,
so time zero and collisions involving only other particles are included.
Finiteness on every horizon and uniqueness of the unordered colliding pair
are derived from the actual scheduled events, not added as certificate fields.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

open Filter
open scoped NNReal Topology BigOperators

variable {N d : ℕ} {ε : ℝ}

private theorem deriv_ramp_step (τ t : ℝ) (w : Boltzmann.Velocity d)
    (hzero : t = τ → w = 0) :
    HasDerivAt (fun s : ℝ => max 0 (s - τ) • w) (if τ < t then w else 0) t ∧
      HasDerivAt (fun s : ℝ => if τ < s then w else 0) 0 t := by
  by_cases hw : w = 0
  · subst w
    constructor <;> simpa using hasDerivAt_const t (0 : Boltzmann.Velocity d)
  have hne : t ≠ τ := fun he => hw (hzero he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_right (not_lt_of_ge hlt.le)]
    constructor
    · apply (hasDerivAt_const t (0 : Boltzmann.Velocity d)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with s hs
      rw [max_eq_left (sub_nonpos.mpr (Set.mem_Iio.mp hs).le), zero_smul]
    · apply (hasDerivAt_const t (0 : Boltzmann.Velocity d)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact ite_eq_right (not_lt_of_ge (Set.mem_Iio.mp hs).le)
  · rw [ite_eq_left hgt]
    constructor
    · have hd : HasDerivAt (fun s : ℝ => (s - τ) • w) w t := by
        simpa using ((hasDerivAt_id t).sub_const τ).smul_const w
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      rw [max_eq_right (sub_nonneg.mpr (Set.mem_Ioi.mp hs).le)]
    · apply (hasDerivAt_const t w).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact ite_eq_left (Set.mem_Ioi.mp hs)

private theorem jump_zero_of_no_particleCollision (p : PhysicalFiniteTrajectory N d ε)
    (i : Fin N) (t : ℝ≥0) (hn : ¬ParticleCollisionAt ε p.rawTrajectory i t)
    (k : Fin p.collisionCount) (he : p.eventTime k = t) :
    p.velocity (k + 1) i - p.velocity k i = 0 := by
  have hi : i ≠ p.first k := by
    intro hei
    apply hn
    rw [← he, hei]
    exact (p.rawTrajectory_collisionAtPair k).firstParticleCollisionAt
  have hj : i ≠ p.second k := by
    intro hej
    apply hn
    rw [← he, hej]
    exact (p.rawTrajectory_collisionAtPair k).secondParticleCollisionAt
  rw [p.collision k k.isLt]
  simp [configurationCollision, hi, hj]

/-- The actual reconstructed phase path obeys equation (1.3) at every
non-particle-collision time, with the exact within-derivative at time zero. -/
theorem rawTrajectory_modifiedFreeFlightAt (p : PhysicalFiniteTrajectory N d ε)
    (i : Fin N) (t : ℝ≥0) (hn : ¬ParticleCollisionAt ε p.rawTrajectory i t) :
    ModifiedFreeFlightAt p.rawTrajectory i t := by
  let w : Fin p.collisionCount → Boltzmann.Velocity d :=
    fun k => p.velocity (k + 1) i - p.velocity k i
  let τ : Fin p.collisionCount → ℝ := fun k => p.eventTime k
  let Q : ℝ → Boltzmann.PhasePoint d := fun s =>
    (p.position 0 i + s • p.velocity 0 i +
      ∑ k : Fin p.collisionCount, max 0 (s - τ k) • w k,
     p.velocity 0 i + ∑ k : Fin p.collisionCount, if τ k < s then w k else 0)
  have hzero (k : Fin p.collisionCount) : (t : ℝ) = τ k → w k = 0 := by
    intro he
    exact jump_zero_of_no_particleCollision p i t hn k
      (NNReal.coe_injective he.symm)
  have hbase : HasDerivAt
      (fun s : ℝ => p.position 0 i + s • p.velocity 0 i)
      (p.velocity 0 i) (t : ℝ) := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (t : ℝ)).smul_const (p.velocity 0 i)).const_add (p.position 0 i)
  have hsumPos := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin p.collisionCount))) =>
      (deriv_ramp_step (τ k) t (w k) (hzero k)).1)
  have hsumVel := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin p.collisionCount))) =>
      (deriv_ramp_step (τ k) t (w k) (hzero k)).2)
  have hvel : (p.rawTrajectory t i).2 =
      p.velocity 0 i + ∑ k : Fin p.collisionCount, if τ k < (t : ℝ) then w k else 0 := by
    change p.velocity 0 i +
      (∑ k : Fin p.collisionCount, if p.eventTime k < t then w k else 0) = _
    simp only [τ, NNReal.coe_lt_coe]
  have hd : HasDerivAt Q ((p.rawTrajectory t i).2, 0) (t : ℝ) := by
    rw [hvel]
    have hv : HasDerivAt (fun s : ℝ => p.velocity 0 i +
        ∑ k : Fin p.collisionCount, if τ k < s then w k else 0) 0 (t : ℝ) := by
      simpa only [Finset.sum_const_zero] using hsumVel.const_add (p.velocity 0 i)
    exact (hbase.add hsumPos).prodMk hv
  have heq : ∀ s ∈ Set.Ici (0 : ℝ),
      originalParticleRealTimePath p.rawTrajectory i s = Q s := by
    intro s hs
    apply Prod.ext
    · change p.position 0 i + (s.toNNReal : ℝ) • p.velocity 0 i +
        (∑ k : Fin p.collisionCount, max 0 ((s.toNNReal : ℝ) - τ k) • w k) = _
      simp [Q, Real.coe_toNNReal s hs]
    · change p.velocity 0 i +
        (∑ k : Fin p.collisionCount, if p.eventTime k < s.toNNReal then w k else 0) = _
      simp [Q, τ, ← NNReal.coe_lt_coe, Real.coe_toNNReal s hs]
  exact hd.hasDerivWithinAt.congr_of_mem heq t.property

private theorem original_of_modified_collision {γ : RawTrajectory d N}
    {t : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (hc : CollisionAtPair ε γ t i j ω) : OriginalCollisionAtPair ε γ t i j ω where
  distinct := hc.precollisional.1
  contact := hc.precollisional.2.1
  firstDiscontinuous := hc.discontinuities.first
  secondDiscontinuous := hc.discontinuities.second
  outgoing := hc.outgoing

/-- Every scheduled event also satisfies the original, signless
Definition 1.1 collision predicate. -/
theorem rawTrajectory_originalCollisionAtPair (p : PhysicalFiniteTrajectory N d ε)
    (k : Fin p.collisionCount) :
    OriginalCollisionAtPair ε p.rawTrajectory (p.eventTime k)
      (p.first k) (p.second k) (p.normal k) :=
  original_of_modified_collision (p.rawTrajectory_collisionAtPair k)

/-- The original pointwise equation holds at every time at which the
selected particle is not in an original collision, including time zero. -/
theorem rawTrajectory_originalFreeFlight (p : PhysicalFiniteTrajectory N d ε) :
    OriginalFreeFlightTrajectory ε p.rawTrajectory := by
  intro i t hn
  apply p.rawTrajectory_modifiedFreeFlightAt i t
  rintro ⟨j, ω, hc⟩
  exact hn ⟨j, ω, original_of_modified_collision hc⟩

/-- The exact original collision-time carrier is the same finite scheduled
event range; no sign condition is inserted into the original definition. -/
theorem rawTrajectory_originalCollisionTimes_eq (p : PhysicalFiniteTrajectory N d ε) :
    originalCollisionTimes ε p.rawTrajectory = Set.range p.eventTime := by
  apply Set.Subset.antisymm
  · rw [← p.rawTrajectory_discontinuityTimes_eq]
    exact originalCollisionTimes_subset_velocityDiscontinuityTimes
  · rintro t ⟨k, rfl⟩
    exact ⟨p.first k, p.second k, p.normal k, p.rawTrajectory_originalCollisionAtPair k⟩

private theorem exactlyDiscontinuous_of_original (p : PhysicalFiniteTrajectory N d ε)
    {t : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (hc : OriginalCollisionAtPair ε p.rawTrajectory t i j ω) :
    ExactlyDiscontinuousPairAt p.rawTrajectory t i j := by
  have ht : t ∈ velocityDiscontinuityTimes p.rawTrajectory := ⟨i, hc.firstDiscontinuous⟩
  rw [p.rawTrajectory_discontinuityTimes_eq] at ht
  obtain ⟨k, rfl⟩ := ht
  have hx := p.rawTrajectory_exactlyDiscontinuousPair k
  have hi := (hx.only i).mp hc.firstDiscontinuous
  have hj := (hx.only j).mp hc.secondDiscontinuous
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (hc.distinct rfl).elim
  · exact hx
  · exact hx.swap
  · exact (hc.distinct rfl).elim

/-- Two original collision witnesses at one physical time have the same
unordered particle pair. This is proved using the actual velocity jumps. -/
theorem rawTrajectory_noSimultaneousCollisions (p : PhysicalFiniteTrajectory N d ε) :
    NoSimultaneousCollisions ε p.rawTrajectory := by
  intro t i j k l ω ω' hc hc'
  exact (exactlyDiscontinuous_of_original p hc).eq_or_swap
    (exactlyDiscontinuous_of_original p hc')

/-- Every horizon is regular because the actual reconstructed event set is
finite; regularity is not an input to the finite-history construction. -/
theorem rawTrajectory_regularTrajectoryOn (p : PhysicalFiniteTrajectory N d ε) (T : ℝ≥0) :
    RegularTrajectoryOn ε p.rawTrajectory T where
  admissible := p.rawTrajectory_admissible
  collisionTimesFinite := by
    change (collisionTimes ε p.rawTrajectory ∩ Set.Iic T).Finite
    rw [p.rawTrajectory_collisionTimes_eq]
    exact (Set.finite_range p.eventTime).inter_of_left (Set.Iic T)

end Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory
