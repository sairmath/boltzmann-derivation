module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A contact displacement cannot remain on a larger sphere


Locked Proposition9.2, complete printed75--78: the original pair-position
displacement is affine in the signed collision time, with intercept zero
or plus/minus epsilon times the collision normal. At a radius larger than
that intercept norm, its sphere level has at most two times and hence is
Lebesgue-null. A zero relative velocity gives an EMPTY level, so no
relative-velocity exceptional-set premise is needed.

This elementary time-section fact does not yet identify the original
contact-source coordinates or prove joint-source boundary nullity. Those
representation and Tonelli steps remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.AffineTimeSphereNullity

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

/-- An affine real-time displacement starting strictly inside a sphere
meets its boundary at only finitely many times, including zero slope. -/
theorem finite_time_sphere_of_norm_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) (r : ℝ) (inside : ‖x‖ < r) :
    Set.Finite {t : ℝ | ‖x + t • v‖ = r} := by
  classical
  by_cases velocityZero : v = 0
  · have empty : {t : ℝ | ‖x + t • v‖ = r} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      simpa only [velocityZero, smul_zero, add_zero] using ne_of_lt inside
    rw [empty]
    exact Set.finite_empty
  have normSquareNonzero : ‖v‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr velocityZero)
  have expansion (t : ℝ) :
      ‖x + t • v‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * t * inner ℝ x v + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  by_cases nonempty : Set.Nonempty {t : ℝ | ‖x + t • v‖ = r}
  · obtain ⟨a, ha⟩ := nonempty
    have baseEquation := expansion a
    rw [ha] at baseEquation
    refine ((Set.finite_singleton (-a - 2 * inner ℝ x v / ‖v‖ ^ 2)).insert a).subset ?_
    intro t ht
    have equation := expansion t
    rw [ht] at equation
    have factor : (t - a) * (‖v‖ ^ 2 * (t + a) + 2 * inner ℝ x v) = 0 := by
      nlinarith [equation, baseEquation]
    rcases mul_eq_zero.mp factor with first | second
    · exact Set.mem_insert_iff.mpr (Or.inl (sub_eq_zero.mp first))
    · have other : t = -a - 2 * inner ℝ x v / ‖v‖ ^ 2 := by
        field_simp [normSquareNonzero]
        nlinarith [second]
      exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr other))
  · rw [Set.not_nonempty_iff_eq_empty.mp nonempty]
    exact Set.finite_empty

/-- The finite signed-time level is null for ordinary one-dimensional
Lebesgue volume, without a nonzero-velocity assumption. -/
theorem volume_time_sphere_eq_zero_of_norm_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) (r : ℝ) (inside : ‖x‖ < r) :
    (volume : Measure ℝ) {t : ℝ | ‖x + t • v‖ = r} = 0 :=
  (finite_time_sphere_of_norm_lt x v r inside).measure_zero volume

end

end Boltzmann.HardSphere.AffineTimeSphereNullity
