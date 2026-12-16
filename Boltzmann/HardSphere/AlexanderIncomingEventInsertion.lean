module

public import Boltzmann.HardSphere.AlexanderHistoryCollisionWord

/-!
# Inserting the actual last incoming collision

An actual collision at `a` and the actual event-free open interval `(a,T)`
give an equivalence from the older incoming events plus that ONE collision
onto all incoming events strictly before `T`. The real times are unchanged.
The event at zero is included when it is the inserted collision; no event
at the observation time is included. No finite-count premise is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical
open scoped NNReal

namespace Boltzmann.HardSphere

/-- Insert the real collision at the end of an event-free gap, preserving
the literal times of all older collisions. -/
def incomingEventInsertEquiv {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    {a T : ℝ≥0} (gap : CollisionFreeInterval ε γ a T) (event : CollisionAt ε γ a) :
    Option {t : ℝ≥0 // CollisionAt ε γ t ∧ t < a} ≃
      {t : ℝ≥0 // CollisionAt ε γ t ∧ t < T} := by
  let assign : Option {t : ℝ≥0 // CollisionAt ε γ t ∧ t < a} →
      {t : ℝ≥0 // CollisionAt ε γ t ∧ t < T}
    | none => ⟨a, event, gap.1⟩
    | some earlier => ⟨earlier.1, earlier.2.1, earlier.2.2.trans gap.1⟩
  apply Equiv.ofBijective assign
  constructor
  · intro first second equal
    have times := congrArg Subtype.val equal
    cases first with
    | none =>
        cases second with
        | none => rfl
        | some earlier => exact (earlier.2.2.ne times.symm).elim
    | some earlier =>
        cases second with
        | none => exact (earlier.2.2.ne times).elim
        | some other => exact congrArg some (Subtype.ext times)
  · intro target
    by_cases equalTime : target.1 = a
    · exact ⟨none, Subtype.ext equalTime.symm⟩
    · have before : target.1 < a := by
        apply lt_of_le_of_ne _ equalTime
        by_contra h
        exact Set.disjoint_left.mp gap.2 ⟨lt_of_not_ge h, target.2.2⟩ target.2.1
      exact ⟨some ⟨target.1, target.2.1, before⟩, rfl⟩

/-- The inserted event has exactly the actual latest collision time. -/
@[simp] theorem incomingEventInsertEquiv_none {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {a T : ℝ≥0}
    (gap : CollisionFreeInterval ε γ a T) (event : CollisionAt ε γ a) :
    (incomingEventInsertEquiv gap event none).1 = a := rfl

/-- No older physical collision time is shifted by the insertion. -/
@[simp] theorem incomingEventInsertEquiv_some {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {a T : ℝ≥0}
    (gap : CollisionFreeInterval ε γ a T) (event : CollisionAt ε γ a)
    (earlier : {t : ℝ≥0 // CollisionAt ε γ t ∧ t < a}) :
    (incomingEventInsertEquiv gap event (some earlier)).1 = earlier.1 := rfl

end Boltzmann.HardSphere
