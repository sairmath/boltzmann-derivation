module

public import Boltzmann.HardSphere.AlexanderScatteringCompletion
public import Boltzmann.HardSphere.AlexanderScatteringTailRealization
public import Boltzmann.HardSphere.AlexanderRealTimeOriginalUniqueness

/-!
# Actual real-time shifts and enlargement of both scattering cuts

Literal original laws translate through genuine local interval solutions.
The constructed two-ended completion is equal to any given whole-real
original with the same tails, by actual incoming uniqueness. Therefore
enlarging either free cut preserves the SAME geometric tail condition.
After any real time shift, a new positive integer window captures both
tails. No countable-time invariance surrogate or new extension premise is
used; arbitrary negative, zero and positive shifts remain in scope.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- Translation preserves every whole-real original law, including
the actual incoming value at a collision at the new origin. -/
theorem RealTimeOriginalHardSphereTrajectory.translateTime
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (s : ℝ) :
    RealTimeOriginalHardSphereTrajectory ε (fun t => Γ (s + t)) := by
  apply realTimeOriginal_of_local_openInterval_realizations
  intro t
  have localOriginal :=
    (original.on_openInterval (a := s + t - 1) (b := s + t + 1) (by linarith)).translateTime s
  refine ⟨s + t - 1 - s, s + t + 1 - s, (fun u => Γ (s + u)), ?_,
    localOriginal, Filter.EventuallyEq.rfl⟩
  constructor <;> linarith

/-- Actual unordered collision uniqueness translates with exactly
the same two labels and oriented normals at the translated event time. -/
theorem RealTimeNoSimultaneousCollisions.translateTime
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (unique : RealTimeNoSimultaneousCollisions ε Γ) (s : ℝ) :
    RealTimeNoSimultaneousCollisions ε (fun t => Γ (s + t)) := by
  intro t i j k l ω ω' first second
  exact unique ((realTimeOriginalCollisionAtPair_translateTime_iff s t).mp first)
    ((realTimeOriginalCollisionAtPair_translateTime_iff s t).mp second)

/-- A given genuine whole-real path equals its explicit two-ended
completion. This derives the free past as well as the free future without
reversing any incoming collision values. -/
theorem RealTimeOriginalHardSphereTrajectory.eq_scatteringCompletion
    {d N : ℕ} {ε left right : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ)
    (positive : 0 < ε) (order : left < right)
    (past : reverseConfigurationVelocities (Γ left) ∈
      alexanderNondegenerateFreeTailDomain d N ε)
    (future : Γ right ∈ alexanderNondegenerateFreeTailDomain d N ε) :
    Γ = alexanderScatteringCompletion Γ left right := by
  have localOriginal := original.on_openInterval (a := left - 1) (b := right + 1) (by linarith)
  have completed := localOriginal.original_scatteringCompletion positive order
    (by constructor <;> linarith) (by constructor <;> linarith) past future
  exact original.trajectory_eq_of_eq_at completed positive left
    (alexanderScatteringCompletion_eqOn Γ left right ⟨le_rfl, order.le⟩).symm

/-- Moving the left cut farther into the past and the right cut farther
into the future preserves the actual endpoint tail conditions. Both closed
cut endpoints and the literal reversed-velocity past cell are retained. -/
theorem RealTimeOriginalHardSphereTrajectory.scatteringTails_extend
    {d N : ℕ} {ε left right earlier later : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ)
    (positive : 0 < ε) (order : left < right)
    (past : reverseConfigurationVelocities (Γ left) ∈
      alexanderNondegenerateFreeTailDomain d N ε)
    (future : Γ right ∈ alexanderNondegenerateFreeTailDomain d N ε)
    (before : earlier ≤ left) (after : right ≤ later) :
    Γ later ∈ alexanderNondegenerateFreeTailDomain d N ε ∧
      reverseConfigurationVelocities (Γ earlier) ∈
        alexanderNondegenerateFreeTailDomain d N ε := by
  have same := original.eq_scatteringCompletion positive order past future
  have actualFuture : Γ later = configurationFreeTransport (later - right) (Γ right) :=
    (congrFun same later).trans (alexanderScatteringCompletion_future Γ order.le after)
  have actualPast : Γ earlier = configurationFreeTransport (earlier - left) (Γ left) :=
    (congrFun same earlier).trans (alexanderScatteringCompletion_past Γ order.le before)
  constructor
  · rw [actualFuture]
    exact alexanderNondegenerateFreeTailDomain_mapsTo (sub_nonneg.mpr after) future
  · rw [actualPast]
    have reversed : reverseConfigurationVelocities
        (configurationFreeTransport (earlier - left) (Γ left)) =
        configurationFreeTransport (left - earlier) (reverseConfigurationVelocities (Γ left)) := by
      funext i
      apply Prod.ext
      · change (Γ left i).1 + (earlier - left) • (Γ left i).2 =
          (Γ left i).1 + (left - earlier) • (-(Γ left i).2)
        rw [smul_neg, ← neg_smul, neg_sub]
      · rfl
    rw [reversed]
    exact alexanderNondegenerateFreeTailDomain_mapsTo (sub_nonneg.mpr before) past

/-- An ARBITRARY real translation admits a new positive integer pair
of scattering cuts. The new endpoints are actual observations `s + m` and `s - m`,
not endpoints of an assumed shifted realization. -/
theorem RealTimeOriginalHardSphereTrajectory.exists_integer_scatteringTails_at
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (positive : 0 < ε)
    (n : ℕ) (nonzero : 0 < n)
    (future : Γ (n : ℝ) ∈ alexanderNondegenerateFreeTailDomain d N ε)
    (past : reverseConfigurationVelocities (Γ (-(n : ℝ))) ∈
      alexanderNondegenerateFreeTailDomain d N ε) (s : ℝ) :
    ∃ m : ℕ, 0 < m ∧
      Γ (s + (m : ℝ)) ∈ alexanderNondegenerateFreeTailDomain d N ε ∧
      reverseConfigurationVelocities (Γ (s + (-(m : ℝ)))) ∈
        alexanderNondegenerateFreeTailDomain d N ε := by
  have positiveN : (0 : ℝ) < n := by exact_mod_cast nonzero
  obtain ⟨m, bound⟩ := exists_nat_gt ((n : ℝ) + |s| + 1)
  have positiveM : (0 : ℝ) < m := by linarith [abs_nonneg s]
  refine ⟨m, by exact_mod_cast positiveM, ?_⟩
  exact original.scatteringTails_extend positive (by linarith) past future
    (by linarith [le_abs_self s]) (by linarith [neg_abs_le s])

end Boltzmann.HardSphere
