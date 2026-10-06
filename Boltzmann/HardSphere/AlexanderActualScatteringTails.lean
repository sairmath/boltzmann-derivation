module

public import Boltzmann.HardSphere.AlexanderScatteringTailDomain
public import Boltzmann.HardSphere.AlexanderVelocityDiagonal
public import Boltzmann.HardSphere.BFKRealTimeCollisionBound
public import Boltzmann.HardSphere.AlexanderOneCollisionBoundaryAlgebra

/-!
# Genuine free tails of actual real-time original trajectories

Original differential laws give exact physical free transport between
noncollisional real endpoints. Nonoverlap and the actual contact trigger
make event-free states strictly separated. These two facts identify
nondegenerate future tails and velocity-reversed PAST tails with the
previously proved open geometric domain.

Reversal is used only on an event-free past half-line, including its
explicitly noncollisional endpoint. No naive reversal across incoming
collision values, global time-reversed certificate or finiteness premise
is hidden in these local tail identifications.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped NNReal

/-- Genuine original laws integrate across a closed event-free REAL
interval, including negative times and the zero-length case. -/
theorem RealTimeOriginalHardSphereTrajectory.alexander_freeTransport_of_noCollision_Icc
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (order : a ≤ b)
    (none : ∀ t ∈ Icc a b, ¬ RealTimeOriginalCollisionAt ε Γ t) :
    Γ b = configurationFreeTransport (b - a) (Γ a) := by
  rcases eq_or_lt_of_le order with rfl | before
  · funext i
    simp only [sub_self, configurationFreeTransport, freeTransport_zero]
  · let T : ℝ≥0 := ⟨b - a, sub_nonneg.mpr order⟩
    have duration : (T : ℝ) = b - a := rfl
    have clock : a + (b - a) = b := by ring
    have gap : OriginalCollisionFreeInterval ε (realTimeTrajectoryRestrictFrom Γ a) 0 T := by
      refine ⟨by change (0 : ℝ) < b - a; exact sub_pos.mpr before,
        Set.disjoint_left.mpr ?_⟩
      rintro t within ⟨i, j, ω, collision⟩
      have realWithin : a + (t : ℝ) ∈ Icc a b := by
        have upper : (t : ℝ) < b - a := within.2
        constructor <;> linarith [t.property]
      exact none _ realWithin ⟨i, j, ω,
        (original.collisionAtPair_restrictFrom_iff a t).mp collision⟩
    have noZero : ¬ OriginalCollisionAt ε (realTimeTrajectoryRestrictFrom Γ a) 0 := by
      rintro ⟨i, j, ω, collision⟩
      have realCollision := (original.collisionAtPair_restrictFrom_iff a 0).mp collision
      exact none a ⟨le_rfl, order⟩ ⟨i, j, ω, by simpa using realCollision⟩
    have affine := (original.restrictFrom a).configurationAffine_on_Icc_of_collisionFree
      gap noZero T ⟨zero_le, le_rfl⟩
    simpa only [realTimeTrajectoryRestrictFrom, clock, NNReal.coe_zero, add_zero,
      sub_zero, duration] using affine

/-- Actual original nonoverlap is strict at every noncollision state.
The contact trigger, not a replacement strict-separation field, proves it. -/
theorem RealTimeOriginalHardSphereTrajectory.alexander_strictSeparation_of_noCollision
    {d N : ℕ} {ε t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (positive : 0 < ε)
    (none : ¬ RealTimeOriginalCollisionAt ε Γ t)
    (i j : Fin N) (different : i ≠ j) :
    ε < dist (Γ t i).1 (Γ t j).1 := by
  apply lt_of_le_of_ne (original.remainsNonoverlapping t i j different)
  intro equal
  obtain ⟨ω, contact⟩ :=
    (exists_contactAtNormal_iff_dist_eq positive (Γ t i).1 (Γ t j).1).mpr equal.symm
  exact none ⟨i, j, ω, original.contact_is_collision different contact⟩

/-- An actual event-free future with nondegenerate velocities belongs
to the SAME open geometric free-tail domain, with its actual initial state. -/
theorem RealTimeOriginalHardSphereTrajectory.alexander_mem_futureTail
    {d N : ℕ} {ε a : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (positive : 0 < ε)
    (none : ∀ t, a ≤ t → ¬ RealTimeOriginalCollisionAt ε Γ t)
    (velocities : AlexanderDistinctVelocities (Γ a)) :
    Γ a ∈ alexanderNondegenerateFreeTailDomain d N ε := by
  intro i j different
  refine ⟨velocities i j different, ?_⟩
  intro t nonnegative
  have affine := original.alexander_freeTransport_of_noCollision_Icc
    (show a ≤ a + t by linarith) (fun s hs => none s hs.1)
  have clock : a + t - a = t := by ring
  rw [clock] at affine
  rw [← affine]
  exact original.alexander_strictSeparation_of_noCollision positive
    (none (a + t) (by linarith)) i j different

/-- The reversed velocities of an actual event-free PAST give the same
open future-tail geometry. The actual incoming value at the noncollision
origin is retained; no reversal through a collision is performed. -/
theorem RealTimeOriginalHardSphereTrajectory.alexander_mem_pastTail
    {d N : ℕ} {ε a : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (positive : 0 < ε)
    (none : ∀ t, t ≤ a → ¬ RealTimeOriginalCollisionAt ε Γ t)
    (velocities : AlexanderDistinctVelocities (Γ a)) :
    reverseConfigurationVelocities (Γ a) ∈ alexanderNondegenerateFreeTailDomain d N ε := by
  intro i j different
  refine ⟨?_, ?_⟩
  · change -(Γ a i).2 ≠ -(Γ a j).2
    exact fun equal => velocities i j different (neg_injective equal)
  · intro t nonnegative
    have affine := original.alexander_freeTransport_of_noCollision_Icc
      (show a - t ≤ a by linarith) (fun s hs => none s hs.2)
    have clock : a - (a - t) = t := by ring
    rw [clock] at affine
    have backward : Γ (a - t) = configurationFreeTransport (-t) (Γ a) := by
      rw [affine]
      funext k
      simp only [configurationFreeTransport, ← freeTransport_add, neg_add_cancel, freeTransport_zero]
    have position (k : Fin N) :
        (configurationFreeTransport t (reverseConfigurationVelocities (Γ a)) k).1 =
          (Γ (a - t) k).1 := by
      rw [backward]
      simp only [configurationFreeTransport, reverseConfigurationVelocities, freeTransport,
        smul_neg, neg_smul]
    rw [position i, position j]
    exact original.alexander_strictSeparation_of_noCollision positive
      (none (a - t) (by linarith)) i j different

end Boltzmann.HardSphere
