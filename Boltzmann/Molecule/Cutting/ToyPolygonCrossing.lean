module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Boltzmann.Molecule.Cutting.ToyAffineCrossing

/-!
# Trigonometric crossing time of the polygon ghost lines

The original affine coefficients are `X = cos theta - c * sin theta` and
`V = (c / tau) * sin theta`. The crossing time uses the mean angle's tangent.
Its cosine, the time scale, and the velocity scale are explicitly nonzero;
Lean's totalized tangent at a pole is not treated as an actual crossing.
These are scalar identities, without collision-order or trajectory claims.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- The exact sine/cosine difference identity behind the polygon crossing
time. The mean-angle cosine is required to exclude tangent poles. -/
theorem toy_polygon_trig_crossing_identity (theta phi : ℝ)
    (hcos : Real.cos ((theta + phi) / 2) ≠ 0) :
    Real.cos theta - Real.cos phi +
      Real.tan ((theta + phi) / 2) * (Real.sin theta - Real.sin phi) = 0 := by
  rw [Real.cos_sub_cos, Real.sin_sub_sin, Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- The two original ghost lines agree at the displayed time. Equality of
the angles or velocities is allowed here; uniqueness is a separate result. -/
theorem toy_polygon_ghost_crossing (theta phi tau c : ℝ)
    (htau : tau ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos ((theta + phi) / 2) ≠ 0) :
    (Real.cos theta - c * Real.sin theta) +
        (tau * (1 + Real.tan ((theta + phi) / 2) / c)) *
          ((c / tau) * Real.sin theta) =
      (Real.cos phi - c * Real.sin phi) +
        (tau * (1 + Real.tan ((theta + phi) / 2) / c)) *
          ((c / tau) * Real.sin phi) := by
  apply sub_eq_zero.mp
  calc
    _ = Real.cos theta - Real.cos phi +
        Real.tan ((theta + phi) / 2) * (Real.sin theta - Real.sin phi) := by
      field_simp
      ring
    _ = 0 := toy_polygon_trig_crossing_identity theta phi hcos

/-- When the sine values differ, the displayed polygon time is the unique
crossing. This reuses scalar affine uniqueness on the original coefficients;
it asserts no ordering of this time relative to any layer or other event. -/
theorem toy_polygon_ghost_crossing_iff (theta phi tau c time : ℝ)
    (htau : tau ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos ((theta + phi) / 2) ≠ 0)
    (hsin : Real.sin theta ≠ Real.sin phi) :
    (Real.cos theta - c * Real.sin theta) + time * ((c / tau) * Real.sin theta) =
        (Real.cos phi - c * Real.sin phi) + time * ((c / tau) * Real.sin phi) ↔
      time = tau * (1 + Real.tan ((theta + phi) / 2) / c) := by
  have hvelocity : (c / tau) * Real.sin theta ≠ (c / tau) * Real.sin phi := by
    intro heq
    exact hsin (mul_left_cancel₀ (div_ne_zero hc htau) heq)
  have htime := (toy_affine_eq_iff
    (Real.cos theta - c * Real.sin theta) ((c / tau) * Real.sin theta)
    (Real.cos phi - c * Real.sin phi) ((c / tau) * Real.sin phi)
    (tau * (1 + Real.tan ((theta + phi) / 2) / c)) hvelocity).mp
      (toy_polygon_ghost_crossing theta phi tau c htau hc hcos)
  rw [toy_affine_eq_iff _ _ _ _ time hvelocity, ← htime]

end Boltzmann.Molecule
