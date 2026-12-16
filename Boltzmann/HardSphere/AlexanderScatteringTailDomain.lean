module

public import Boltzmann.HardSphere.AlexanderOriginalZeroChronology

/-!
# Open nondegenerate free tails on the whole future half-line

Strict separation on every future time is not a compact-time condition.
With NONZERO relative velocity it has an exact finite strict-inequality
description, hence is open. Zero relative velocities are not silently
included in this openness claim. Both approaching and receding pairs are
retained, including the zero radial coefficient and time zero.

This supplies a local ingredient for a closed-null exceptional-set
construction, not such a construction itself. No assertion of conullness,
full-flow invariance or global scattering realization is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped InnerProductSpace NNReal Topology

/-- Exact positivity of a coercive quadratic on the CLOSED future
half-line, expressed using only strict inequalities. -/
theorem alexander_quadratic_pos_on_nonneg_iff {a b c : ℝ} (positive : 0 < a) :
    (∀ t : ℝ, 0 ≤ t → 0 < a * t ^ 2 + 2 * b * t + c) ↔
      0 < c ∧ (0 < b ∨ b ^ 2 < a * c) := by
  constructor
  · intro allTimes
    refine ⟨by simpa using allTimes 0 le_rfl, ?_⟩
    by_cases receding : 0 < b
    · exact Or.inl receding
    · have atMinimum := allTimes (-b / a)
        (div_nonneg (neg_nonneg.mpr (le_of_not_gt receding)) positive.le)
      have formula : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c =
          (a * c - b ^ 2) / a := by
        field_simp
        ring
      rw [formula] at atMinimum
      have numerator := (lt_div_iff₀ positive).mp atMinimum
      exact Or.inr (by nlinarith)
  · rintro ⟨initial, receding | discriminant⟩ t nonnegative
    · have := mul_nonneg receding.le nonnegative
      have := mul_nonneg positive.le (sq_nonneg t)
      nlinarith
    · have product : 0 < a * (a * t ^ 2 + 2 * b * t + c) := by
        nlinarith [sq_nonneg (a * t + b)]
      exact (mul_pos_iff_of_pos_left positive).mp product

/-- The precise pairwise scattering-tail inequality. Positive speed is
equivalent to NONZERO relative velocity, not an assumed contact bound. -/
theorem alexander_nondegenerate_freeTail_iff
    {d : ℕ} {ε : ℝ} (nonnegative : 0 ≤ ε)
    (q v : Boltzmann.Position d) :
    (v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → ε < ‖q + t • v‖) ↔
      0 < ‖v‖ ^ 2 ∧ 0 < ‖q‖ ^ 2 - ε ^ 2 ∧
        (0 < inner ℝ q v ∨
          (inner ℝ q v) ^ 2 < ‖v‖ ^ 2 * (‖q‖ ^ 2 - ε ^ 2)) := by
  have expansion (t : ℝ) : ‖q + t • v‖ ^ 2 - ε ^ 2 =
      ‖v‖ ^ 2 * t ^ 2 + 2 * inner ℝ q v * t + (‖q‖ ^ 2 - ε ^ 2) := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  constructor
  · rintro ⟨different, separated⟩
    have speed : 0 < ‖v‖ ^ 2 := by
      have := norm_pos_iff.mpr different
      positivity
    refine ⟨speed, (alexander_quadratic_pos_on_nonneg_iff speed).mp ?_⟩
    intro t ht
    rw [← expansion]
    exact sub_pos.mpr ((sq_lt_sq₀ nonnegative (norm_nonneg _)).mpr (separated t ht))
  · rintro ⟨speed, inequalities⟩
    refine ⟨?_, fun t ht => ?_⟩
    · intro zero
      simp only [zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, lt_self_iff_false] at speed
    · apply (sq_lt_sq₀ nonnegative (norm_nonneg _)).mp
      apply sub_pos.mp
      rw [expansion]
      exact (alexander_quadratic_pos_on_nonneg_iff speed).mpr inequalities t ht

/-- Every distinct physical pair has nonzero relative velocity and
strict free separation for ALL nonnegative real times. -/
def alexanderNondegenerateFreeTailDomain (d N : ℕ) (ε : ℝ) :
    Set (Boltzmann.Configuration d N) :=
  {Z | ∀ i j : Fin N, i ≠ j →
    (Z i).2 ≠ (Z j).2 ∧ ∀ t : ℝ, 0 ≤ t →
      ε < dist (configurationFreeTransport t Z i).1
        (configurationFreeTransport t Z j).1}

/-- Carrier-exact finite inequalities for the actual configuration
domain. Reversing the ordered presentation changes neither physical pair. -/
theorem mem_alexanderNondegenerateFreeTailDomain_iff
    {d N : ℕ} {ε : ℝ} (nonnegative : 0 ≤ ε)
    (Z : Boltzmann.Configuration d N) :
    Z ∈ alexanderNondegenerateFreeTailDomain d N ε ↔
      ∀ i j : Fin N, i ≠ j →
        0 < ‖(Z i).2 - (Z j).2‖ ^ 2 ∧
        0 < ‖(Z i).1 - (Z j).1‖ ^ 2 - ε ^ 2 ∧
        (0 < inner ℝ ((Z i).1 - (Z j).1) ((Z i).2 - (Z j).2) ∨
          (inner ℝ ((Z i).1 - (Z j).1) ((Z i).2 - (Z j).2)) ^ 2 <
            ‖(Z i).2 - (Z j).2‖ ^ 2 * (‖(Z i).1 - (Z j).1‖ ^ 2 - ε ^ 2)) := by
  have distance (i j : Fin N) (t : ℝ) :
      dist (configurationFreeTransport t Z i).1 (configurationFreeTransport t Z j).1 =
        ‖((Z i).1 - (Z j).1) + t • ((Z i).2 - (Z j).2)‖ := by
    rw [dist_eq_norm]
    unfold configurationFreeTransport freeTransport
    congr 1
    module
  constructor
  · intro tail i j different
    apply (alexander_nondegenerate_freeTail_iff nonnegative _ _).mp
    refine ⟨sub_ne_zero.mpr (tail i j different).1, ?_⟩
    intro t ht
    rw [← distance]
    exact (tail i j different).2 t ht
  · intro inequalities i j different
    have pair := (alexander_nondegenerate_freeTail_iff nonnegative _ _).mpr
      (inequalities i j different)
    refine ⟨sub_ne_zero.mp pair.1, ?_⟩
    intro t ht
    rw [distance]
    exact pair.2 t ht

/-- The whole infinite-horizon tail domain is OPEN. Its proof uses the
finite strict-inequality description, not compact time projection. -/
theorem isOpen_alexanderNondegenerateFreeTailDomain
    (d N : ℕ) {ε : ℝ} (nonnegative : 0 ≤ ε) :
    IsOpen (alexanderNondegenerateFreeTailDomain d N ε) := by
  have carrier : alexanderNondegenerateFreeTailDomain d N ε =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_different : i ≠ j),
        {Z : Boltzmann.Configuration d N |
          0 < ‖(Z i).2 - (Z j).2‖ ^ 2 ∧
          0 < ‖(Z i).1 - (Z j).1‖ ^ 2 - ε ^ 2 ∧
          (0 < inner ℝ ((Z i).1 - (Z j).1) ((Z i).2 - (Z j).2) ∨
            (inner ℝ ((Z i).1 - (Z j).1) ((Z i).2 - (Z j).2)) ^ 2 <
              ‖(Z i).2 - (Z j).2‖ ^ 2 * (‖(Z i).1 - (Z j).1‖ ^ 2 - ε ^ 2))} := by
    ext Z
    simp only [mem_iInter, mem_ofPred_eq,
      mem_alexanderNondegenerateFreeTailDomain_iff nonnegative]
  rw [carrier]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _different
  simp only [ofPred_and, ofPred_or]
  apply IsOpen.inter (isOpen_lt continuous_const (by fun_prop))
  apply IsOpen.inter (isOpen_lt continuous_const (by fun_prop))
  exact (isOpen_lt continuous_const (by fun_prop)).union (isOpen_lt (by fun_prop) (by fun_prop))

/-- A whole-future tail supplies every original compact chronology cell,
with its exact initial and terminal endpoints. -/
theorem alexanderNondegenerateFreeTailDomain_subset_zeroChronology
    {d N : ℕ} {ε : ℝ} (T : ℝ≥0) :
    alexanderNondegenerateFreeTailDomain d N ε ⊆
      originalZeroCollisionChronologyDomain d N ε T := by
  intro Z tail t _within i j different
  exact (tail i j different).2 t t.property

/-- Any actual original trajectory from this open tail cell is literally
free for its ENTIRE future, including time zero. -/
theorem OriginalHardSphereTrajectory.eq_freeTransport_of_nondegenerateFreeTail
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (positive : 0 < ε)
    (tail : Z ∈ alexanderNondegenerateFreeTailDomain d N ε) (t : ℝ≥0) :
    γ t = configurationFreeTransport (t : ℝ) Z :=
  original.eq_freeTransport_on_Icc_of_zeroChronology positive
    (alexanderNondegenerateFreeTailDomain_subset_zeroChronology t tail) t ⟨zero_le, le_rfl⟩

/-- No original collision of any unordered pair occurs in this future.
This is a conclusion about the actual path, not a trajectory premise. -/
theorem OriginalHardSphereTrajectory.noCollision_of_nondegenerateFreeTail
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (positive : 0 < ε)
    (tail : Z ∈ alexanderNondegenerateFreeTailDomain d N ε) (t : ℝ≥0) :
    ¬ OriginalCollisionAt ε γ t :=
  original.noCollision_on_Icc_of_zeroChronology positive
    (alexanderNondegenerateFreeTailDomain_subset_zeroChronology t tail) t ⟨zero_le, le_rfl⟩

end Boltzmann.HardSphere
