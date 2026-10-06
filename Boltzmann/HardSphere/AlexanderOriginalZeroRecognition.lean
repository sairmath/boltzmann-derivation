module

public import Boltzmann.HardSphere.AlexanderOriginalZeroChronology

/-!
# Recognizing actual zero-collision chronology cells

An actual collision-free interval with free endpoints determines the
geometric zero-collision cell from its incoming left state. Nonoverlap
and the literal contact trigger make all actual pair distances strict;
the endpoint-safe affine theorem transfers this fact to the entire
closed free-transport horizon. The zero horizon is handled independently
without asking for an impossible strict interval from a time to itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

private theorem OriginalHardSphereTrajectory.strictSeparation_of_noCollision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a : ℝ≥0} (noCollision : ¬ OriginalCollisionAt ε γ a)
    (i j : Fin N) (distinct : i ≠ j) :
    ε < dist (γ a i).1 (γ a j).1 := by
  have separated := original.remainsNonoverlapping a i j distinct
  apply lt_of_le_of_ne separated
  intro contact
  exact noCollision ((original.originalCollisionAt_iff_exists_dist_eq hε).mpr
    ⟨i, j, distinct, contact.symm⟩)

/-- A genuinely free actual phase lies in the zero-horizon geometric
cell. This degenerate-horizon statement needs neither a positive gap nor
any assertion about a candidate freely continued trajectory. -/
theorem OriginalHardSphereTrajectory.mem_zeroChronologyDomain_zero_of_noCollision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a : ℝ≥0} (noCollision : ¬ OriginalCollisionAt ε γ a) :
    γ a ∈ originalZeroCollisionChronologyDomain d N ε 0 := by
  apply mem_originalZeroCollisionChronologyDomain_zero_iff.mpr
  exact original.strictSeparation_of_noCollision hε noCollision

/-- Every actual strictly ordered collision-free interval whose endpoints
are free is recognized by the geometric zero-collision cell at its left
state. The actual gap carries `a < b`; the full closed horizon has length
`b-a`, so incoming endpoint states and time order remain explicit. -/
theorem OriginalHardSphereTrajectory.mem_zeroChronologyDomain_of_collisionFree
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a b : ℝ≥0} (gap : OriginalCollisionFreeInterval ε γ a b)
    (noCollisionAtLeft : ¬ OriginalCollisionAt ε γ a)
    (noCollisionAtRight : ¬ OriginalCollisionAt ε γ b) :
    γ a ∈ originalZeroCollisionChronologyDomain d N ε (b - a) := by
  intro s hs i j distinct
  have absoluteTime : a + s ∈ Icc a b := by
    refine ⟨le_add_of_nonneg_right zero_le, ?_⟩
    calc
      a + s ≤ a + (b - a) := add_le_add (le_refl a) hs.2
      _ = b := add_tsub_cancel_of_le gap.1.le
  have noCollision : ¬ OriginalCollisionAt ε γ (a + s) := by
    rcases eq_or_lt_of_le absoluteTime.1 with atLeft | afterLeft
    · simpa only [← atLeft] using noCollisionAtLeft
    rcases eq_or_lt_of_le absoluteTime.2 with atRight | beforeRight
    · simpa only [atRight] using noCollisionAtRight
    exact Set.disjoint_left.mp gap.2 ⟨afterLeft, beforeRight⟩
  have affine : γ (a + s) = configurationFreeTransport (s : ℝ) (γ a) := by
    simpa only [NNReal.coe_add, add_sub_cancel_left] using
      original.configurationAffine_on_Icc_of_collisionFree gap noCollisionAtLeft
        (a + s) absoluteTime
  have strict := original.strictSeparation_of_noCollision hε noCollision i j distinct
  rw [affine] at strict
  exact strict

end Boltzmann.HardSphere
