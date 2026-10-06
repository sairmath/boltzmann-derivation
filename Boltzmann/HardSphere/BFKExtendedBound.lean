module

public import Boltzmann.HardSphere.BFKRawCollisionBound

/-!
# The printed Appendix A extended-dynamics bound

The proved optional-reflection BFK estimate implies the paper's larger
pair-state bound. The zero- and one-particle cases are handled from the
actual distinct-particle collision carrier, not by multiplying a positive
upper bound by a zero number of pairs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

/-- With fewer than two particles the genuine collision set is empty. -/
theorem collisionTimes_eq_empty_of_particles_le_one {d N : ℕ} {epsilon : ℝ}
    (gamma : RawTrajectory d N) (hN : N ≤ 1) : collisionTimes epsilon gamma = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨i, j, omega, collision⟩
  have he : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  exact collision.precollisional.1 he

/-- The ordinary numerical bound is below the printed extended bound
whenever there is at least one actual unordered particle pair. -/
theorem bFKCollisionBound_le_extendedCollisionBound {N : ℕ} (hN : 2 ≤ N) :
    bFKCollisionBound N ≤ extendedCollisionBound N := by
  have hpair : 1 ≤ Nat.choose N 2 := Nat.one_le_iff_ne_zero.mpr
    (Nat.choose_pos hN).ne'
  have hpairReal : (1 : ℝ) ≤ (Nat.choose N 2 : ℝ) := by exact_mod_cast hpair
  unfold extendedCollisionBound
  exact le_mul_of_one_le_left (bFKCollisionBound_nonneg N) hpairReal

/-- The established BFK trajectory theorem implies the exact Appendix A
collision-count predicate, including its empty-particle-pair boundary cases. -/
theorem SatisfiesBFKCollisionBound.satisfiesExtendedCollisionBound
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (bound : SatisfiesBFKCollisionBound epsilon gamma) :
    SatisfiesExtendedCollisionBound epsilon gamma := by
  refine ⟨bound.admissible, bound.collisionTimesFinite, ?_⟩
  by_cases hN : 2 ≤ N
  · exact bound.collisionCount_le.trans (bFKCollisionBound_le_extendedCollisionBound hN)
  · rw [collisionTimes_eq_empty_of_particles_le_one gamma (by omega), Set.ncard_empty,
      Nat.cast_zero]
    exact extendedCollisionBound_nonneg N

end Boltzmann.HardSphere
