module

public import Boltzmann.HardSphere.MeasurableNormalReflection
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Native perpendicular ball volumes



Locked source: arXiv:2408.07818v3, Proposition 9.3(2), printed page 80,
the two intrinsic perpendicular integrals in (9.32)--(9.34).

The native closed-ball volume is independent of the unit normal. Its exact
radius scaling has exponent `d - 1`, with a finite reference unit-ball
constant. These are intrinsic Euclidean subspace volumes, not restrictions
of ambient velocity volume to hyperplanes. No collision source, conditional
measure, or bound on a source profile is assumed or asserted.

An actual unit normal suffices for every natural dimension. The closed-ball
scaling formula includes the zero-dimensional perpendicular space and radius
zero; it does not introduce a spurious nontriviality hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePerpendicularBallVolume

open MeasureTheory Module MeasurableNormalReflection
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem finrank_perpendicular (omega : CollisionNormal d) :
    Module.finrank ℝ (Submodule.span ℝ {(omega : Velocity d)})ᗮ = d - 1 := by
  have nonzero : (omega : Velocity d) ≠ 0 := by
    intro equal
    exact zero_ne_one (by
      simpa only [equal, norm_zero] using CollisionNormal.norm_coe omega)
  have dimension := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ {(omega : Velocity d)})
  rw [finrank_span_singleton nonzero, finrank_euclideanSpace_fin] at dimension
  omega

/-- Reflection preserves the exact native closed-ball volume, uniformly in
the target normal and for every real radius. -/
theorem volume_closedBall_eq_reference
    (omega0 omega : CollisionNormal d) (R : ℝ) :
    (volume : Measure (Submodule.span ℝ {(omega : Velocity d)})ᗮ)
        (Metric.closedBall 0 R) =
      (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
        (Metric.closedBall 0 R) := by
  have preimage : (perpendicularReflection omega0 omega) ⁻¹'
      Metric.closedBall (0 : (Submodule.span ℝ {(omega : Velocity d)})ᗮ) R =
      Metric.closedBall (0 : (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ) R := by
    ext w
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      (perpendicularReflection omega0 omega).norm_map]
  have same := (measurePreserving_perpendicularReflection omega0 omega).measure_preimage
    (s := Metric.closedBall 0 R) measurableSet_closedBall.nullMeasurableSet
  rw [preimage] at same
  exact same.symm

/-- Every intrinsic native perpendicular closed ball has finite volume. -/
theorem volume_closedBall_lt_top (omega : CollisionNormal d) (R : ℝ) :
    (volume : Measure (Submodule.span ℝ {(omega : Velocity d)})ᗮ)
      (Metric.closedBall 0 R) < ∞ :=
  measure_closedBall_lt_top

/-- Exact scaling by `R ^ (d - 1)` with a normal-independent native reference
unit-ball constant. The formula remains valid when the perpendicular space
is zero-dimensional and when `R = 0`. -/
theorem volume_closedBall_eq_radius_pow_mul_reference_unit
    (omega0 omega : CollisionNormal d) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (Submodule.span ℝ {(omega : Velocity d)})ᗮ)
        (Metric.closedBall 0 R) =
      ENNReal.ofReal (R ^ (d - 1)) *
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1) := by
  rw [Measure.addHaar_closedBall' volume (0 :
    (Submodule.span ℝ {(omega : Velocity d)})ᗮ) hR,
    finrank_perpendicular omega, volume_closedBall_eq_reference omega0 omega 1]

end

end Boltzmann.HardSphere.NativePerpendicularBallVolume
