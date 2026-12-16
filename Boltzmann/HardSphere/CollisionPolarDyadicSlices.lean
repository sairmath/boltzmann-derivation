module

public import Boltzmann.HardSphere.CollisionPolarCapVolume
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Finite dyadic integration of the actual polar-angle inverse

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the joint angular-volume step following (9.28),
complete printed pages 78--79.

The perpendicular norm of an actual collision normal lies in [0,1].
For every finite N it belongs either to the cap of width 2^(-N), or to
one of the literal shells 2^(-(k+1)) < s <= 2^(-k), k < N. The minimum
with V bounds the small cap, including s=0; each other shell is bounded
by C times the inverse of its lower endpoint. Enlarging those shells to
their containing caps gives the exact finite sum below from the proved
unnormalized collision-sphere cap estimate.

All constants stay in ENNReal, including infinity and zero. N=0 and d=1
are retained. No limit, logarithmic simplification, assumed angular-volume
law, source identity, or Proposition 9.3 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.CollisionPolarDyadicSlices

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem perpendicular_norm_le_one
    {d : ℕ} (axis omega : CollisionNormal d) :
    ‖(omega : Velocity d) -
      ⟪(omega : Velocity d), (axis : Velocity d)⟫_ℝ • (axis : Velocity d)‖ ≤ 1 := by
  let K : Submodule ℝ (Velocity d) := Submodule.span ℝ {(axis : Velocity d)}
  have bounded := Submodule.norm_starProjection_apply_le Kᗮ (omega : Velocity d)
  rw [Submodule.starProjection_orthogonal_val] at bounded
  have projection : K.starProjection (omega : Velocity d) =
      ⟪(axis : Velocity d), (omega : Velocity d)⟫_ℝ • (axis : Velocity d) :=
    Submodule.starProjection_unit_singleton ℝ (CollisionNormal.norm_coe axis)
      (omega : Velocity d)
  rw [projection, real_inner_comm (omega : Velocity d) (axis : Velocity d),
    CollisionNormal.norm_coe] at bounded
  exact bounded

private theorem finite_dyadic_cover (s : ℝ) (hs : s ≤ 1) (N : ℕ) :
    s ≤ ((2 : ℝ) ^ N)⁻¹ ∨
      ∃ k ∈ Finset.range N,
        ((2 : ℝ) ^ (k + 1))⁻¹ < s ∧ s ≤ ((2 : ℝ) ^ k)⁻¹ := by
  induction N with
  | zero =>
      exact Or.inl (by simpa only [pow_zero, inv_one] using hs)
  | succ N ih =>
      by_cases small : s ≤ ((2 : ℝ) ^ (N + 1))⁻¹
      · exact Or.inl small
      · apply Or.inr
        rcases ih with below | ⟨k, hk, lower, upper⟩
        · exact ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N),
            lt_of_not_ge small, below⟩
        · exact ⟨k, Finset.mem_range.mpr
            (lt_trans (Finset.mem_range.mp hk) (Nat.lt_succ_self N)), lower, upper⟩

/-- Integrate the actual angular inverse bound over finitely many literal
dyadic shells, using the proved cap measures rather than an abstract cap
estimate. The zero-angle and all ENNReal boundary cases remain totalized. -/
theorem lintegral_min_inv_perpendicular_le_finite_dyadic
    {d : ℕ} (hd : 0 < d) (axis : CollisionNormal d)
    (V C : ℝ≥0∞) (N : ℕ) :
    let q : ℕ → ℝ := fun k => ((2 : ℝ) ^ k)⁻¹
    let s : CollisionNormal d → ℝ := fun omega =>
      ‖(omega : Velocity d) -
        ⟪(omega : Velocity d), (axis : Velocity d)⟫_ℝ • (axis : Velocity d)‖
    (∫⁻ omega, min V (C * (ENNReal.ofReal (s omega))⁻¹)
      ∂collisionSphereMeasure d) ≤
      V * ((d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q N) ^ (d - 1)) +
      ∑ k ∈ Finset.range N,
        (C * (ENNReal.ofReal (q (k + 1)))⁻¹) *
          ((d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q k) ^ (d - 1)) := by
  classical
  let q : ℕ → ℝ := fun k => ((2 : ℝ) ^ k)⁻¹
  let s : CollisionNormal d → ℝ := fun omega =>
    ‖(omega : Velocity d) -
      ⟪(omega : Velocity d), (axis : Velocity d)⟫_ℝ • (axis : Velocity d)‖
  let cap : ℕ → Set (CollisionNormal d) := fun k => {omega | s omega ≤ q k}
  let weight : ℕ → ℝ≥0∞ := fun k => C * (ENNReal.ofReal (q (k + 1)))⁻¹
  let factor : ℕ → ℝ≥0∞ := fun k =>
    (d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q k) ^ (d - 1)
  let low : CollisionNormal d → ℝ≥0∞ := (cap N).indicator (fun _ => V)
  let high : ℕ → CollisionNormal d → ℝ≥0∞ :=
    fun k => (cap k).indicator (fun _ => weight k)
  change (∫⁻ omega, min V (C * (ENNReal.ofReal (s omega))⁻¹)
    ∂collisionSphereMeasure d) ≤ V * factor N + ∑ k ∈ Finset.range N, weight k * factor k
  have capMeasurable (k : ℕ) : MeasurableSet (cap k) :=
    CollisionPolarCapVolume.measurableSet_collisionPolarCap axis (q k)
  have lowMeasurable : Measurable low :=
    measurable_const.indicator (capMeasurable N)
  have highMeasurable (k : ℕ) : Measurable (high k) :=
    measurable_const.indicator (capMeasurable k)
  have capBound (k : ℕ) : collisionSphereMeasure d (cap k) ≤ factor k :=
    CollisionPolarCapVolume.collisionSphereMeasure_polarCap_le hd axis (q k)
      (by dsimp only [q]; positivity)
  have pointwise (omega : CollisionNormal d) :
      min V (C * (ENNReal.ofReal (s omega))⁻¹) ≤
        low omega + ∑ k ∈ Finset.range N, high k omega := by
    rcases finite_dyadic_cover (s omega) (perpendicular_norm_le_one axis omega) N with
      small | ⟨k, hk, lower, upper⟩
    · have small_mem : omega ∈ cap N := small
      have low_eq : low omega = V := Set.indicator_of_mem small_mem (fun _ => V)
      calc
        _ ≤ V := min_le_left _ _
        _ = low omega := low_eq.symm
        _ ≤ low omega + ∑ k ∈ Finset.range N, high k omega :=
          le_add_of_nonneg_right bot_le
    · have inverse_bound : (ENNReal.ofReal (s omega))⁻¹ ≤
          (ENNReal.ofReal (q (k + 1)))⁻¹ :=
        ENNReal.inv_le_inv' (ENNReal.ofReal_le_ofReal lower.le)
      have upper_mem : omega ∈ cap k := upper
      have high_eq : high k omega = weight k :=
        Set.indicator_of_mem upper_mem (fun _ => weight k)
      calc
        _ ≤ C * (ENNReal.ofReal (s omega))⁻¹ := min_le_right _ _
        _ ≤ weight k := mul_le_mul_right inverse_bound C
        _ = high k omega := high_eq.symm
        _ ≤ ∑ j ∈ Finset.range N, high j omega :=
          Finset.single_le_sum (f := fun j => high j omega) (fun _ _ => bot_le) hk
        _ ≤ low omega + ∑ j ∈ Finset.range N, high j omega :=
          le_add_of_nonneg_left bot_le
  have majorantIntegral :
      (∫⁻ omega, low omega + ∑ k ∈ Finset.range N, high k omega
        ∂collisionSphereMeasure d) =
      V * collisionSphereMeasure d (cap N) +
        ∑ k ∈ Finset.range N, weight k * collisionSphereMeasure d (cap k) := by
    rw [lintegral_add_left lowMeasurable,
      lintegral_finsetSum (Finset.range N) (fun k _ => highMeasurable k)]
    have lowIntegral : (∫⁻ omega, low omega ∂collisionSphereMeasure d) =
        V * collisionSphereMeasure d (cap N) :=
      lintegral_indicator_const (capMeasurable N) V
    rw [lowIntegral]
    apply congrArg (fun z => V * collisionSphereMeasure d (cap N) + z)
    apply Finset.sum_congr rfl
    intro k _
    exact lintegral_indicator_const (capMeasurable k) (weight k)
  calc
    _ ≤ ∫⁻ omega, low omega + ∑ k ∈ Finset.range N, high k omega
        ∂collisionSphereMeasure d := lintegral_mono pointwise
    _ = V * collisionSphereMeasure d (cap N) +
        ∑ k ∈ Finset.range N, weight k * collisionSphereMeasure d (cap k) :=
      majorantIntegral
    _ ≤ V * factor N + ∑ k ∈ Finset.range N, weight k * factor k :=
      add_le_add (mul_le_mul_right (capBound N) V)
        (Finset.sum_le_sum (fun k _ => mul_le_mul_right (capBound k) (weight k)))

end

end Boltzmann.HardSphere.CollisionPolarDyadicSlices
