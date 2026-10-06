module

public import Boltzmann.HardSphere.CollisionBounds
public import Boltzmann.HardSphere.Trajectory

/-!
# Finite collision data on regular trajectories

Paper Definition 3.7 assumes only a discrete collision set.  Finiteness on a
bounded horizon belongs to the regular dynamics after exceptional initial data
have been removed.  This file keeps those two levels separate.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- Collision times in the closed nonnegative interval `[0,T]`. -/
def collisionTimesUpTo {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (T : ℝ≥0) : Set ℝ≥0 :=
  collisionTimes ε γ ∩ Set.Iic T

/-- An admissible trajectory whose collisions are finite on one fixed closed
horizon.  The finiteness field is deliberately absent from
`AdmissibleTrajectory`. -/
structure RegularTrajectoryOn {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (T : ℝ≥0) : Prop where
  admissible : AdmissibleTrajectory ε γ
  collisionTimesFinite : (collisionTimesUpTo ε γ T).Finite

/-- The exact finite set of collision times supplied by a regular-horizon
witness. -/
def RegularTrajectoryOn.collisionTimeFinset {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} (h : RegularTrajectoryOn ε γ T) :
    Finset ℝ≥0 :=
  h.collisionTimesFinite.toFinset

@[simp]
theorem RegularTrajectoryOn.mem_collisionTimeFinset {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T t : ℝ≥0} (h : RegularTrajectoryOn ε γ T) :
    t ∈ h.collisionTimeFinset ↔ CollisionAt ε γ t ∧ t ≤ T := by
  rw [RegularTrajectoryOn.collisionTimeFinset,
    Set.Finite.mem_toFinset h.collisionTimesFinite]
  rfl

/-- The number of collisions on `[0,T]`.  Admissibility makes the colliding
unordered pair unique at each time, so counting times counts collision events. -/
def RegularTrajectoryOn.collisionCount {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} (_h : RegularTrajectoryOn ε γ T) : ℕ :=
  (collisionTimesUpTo ε γ T).ncard

theorem RegularTrajectoryOn.collisionCount_eq_card {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} (h : RegularTrajectoryOn ε γ T) :
    h.collisionCount = h.collisionTimeFinset.card := by
  exact Set.ncard_eq_toFinset_card _ h.collisionTimesFinite

/-- Regularity on a larger horizon restricts to every smaller horizon. -/
theorem RegularTrajectoryOn.mono {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T T' : ℝ≥0}
    (h : RegularTrajectoryOn ε γ T') (hTT' : T ≤ T') :
    RegularTrajectoryOn ε γ T where
  admissible := h.admissible
  collisionTimesFinite := h.collisionTimesFinite.subset (by
    rintro t ⟨ht, htT⟩
    exact ⟨ht, htT.trans hTT'⟩)

/-- A uniform real-valued bound on the total collision count of one
admissible trajectory.  The real codomain matches the explicit `Real.rpow`
formula quoted from BFK. -/
structure GlobalCollisionBound {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (B : ℝ) : Prop where
  admissible : AdmissibleTrajectory ε γ
  collisionTimesFinite : (collisionTimes ε γ).Finite
  collisionCount_le : ((collisionTimes ε γ).ncard : ℝ) ≤ B

/-- Any realized global collision bound is necessarily nonnegative. -/
theorem GlobalCollisionBound.bound_nonneg {d N : ℕ} {ε B : ℝ}
    {γ : RawTrajectory d N} (h : GlobalCollisionBound ε γ B) : 0 ≤ B :=
  (Nat.cast_nonneg (collisionTimes ε γ).ncard).trans h.collisionCount_le

/-- The exact ordinary hard-ball numerical bound quoted from BFK.  This is a
trajectory predicate, not an assertion that the cited theorem has been proved. -/
def SatisfiesBFKCollisionBound {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) : Prop :=
  GlobalCollisionBound ε γ (bFKCollisionBound N)

/-- The exact Appendix A numerical bound for E-dynamics.  Its derivation from
the subcollection billiard input remains a separate theorem obligation. -/
def SatisfiesExtendedCollisionBound {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) : Prop :=
  GlobalCollisionBound ε γ (extendedCollisionBound N)

/-- A global finite collision set gives regularity on every finite horizon. -/
theorem GlobalCollisionBound.regularTrajectoryOn {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {B : ℝ} (h : GlobalCollisionBound ε γ B)
    (T : ℝ≥0) : RegularTrajectoryOn ε γ T where
  admissible := h.admissible
  collisionTimesFinite := h.collisionTimesFinite.inter_of_left (Set.Iic T)

/-- Collision times on a finite horizon form a subset of the global collision
set. -/
theorem collisionTimesUpTo_subset {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T : ℝ≥0} :
    collisionTimesUpTo ε γ T ⊆ collisionTimes ε γ :=
  Set.inter_subset_left

end

end Boltzmann.HardSphere
