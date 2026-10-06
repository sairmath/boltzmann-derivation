module

public import Boltzmann.Molecule.Cutting.ToyPolygonCrossing
public import Boltzmann.Molecule.Cutting.ToyPolygonVelocity

/-!
# Exact crossing times on the original even-polygon labels

The half-step rotated polygon's sine injectivity excludes a zero cosine
at the mean angle of distinct original labels. For even N >= 6 and positive
tau, the existing actual velocity injectivity also excludes a zero tangent
scale. The original affine crossing time therefore has its precise tangent
formula without a separately assumed pole or velocity-distinctness premise.
No principal-angle reduction, event ordering, or physical trajectory is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Distinct original labels of the half-step rotated even polygon cannot
have a mean angle at a tangent pole. -/
theorem toy_polygon_mean_cos_ne_zero (N : ℕ) (heven : Even N) (hpositive : 0 < N)
    (first second : Fin N) (hne : first ≠ second) :
    Real.cos (((2 * (first.val : ℝ) - 1 / 2) * (Real.pi / N) +
      (2 * (second.val : ℝ) - 1 / 2) * (Real.pi / N)) / 2) ≠ 0 := by
  intro hcos
  apply hne
  apply toy_polygon_sine_injective N heven hpositive
  apply sub_eq_zero.mp
  rw [Real.sin_sub_sin, hcos, mul_zero]

/-- The existing affine crossing time of two distinct original polygon
labels equals the displayed mean-angle formula. All coefficient functions
are the original ones, and no principal representative of the mean is chosen. -/
theorem toy_polygon_crossingTime_eq (N : ℕ) (heven : Even N) (hsize : 6 ≤ N)
    (tau : ℝ) (htau : 0 < tau) (first second : Fin N) (hne : first ≠ second) :
    let angle := fun label : Fin N => (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / N)
    let c := Real.tan (2 * (Real.pi / N))
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    toyAffineCrossingTime X V first second =
      tau * (1 + Real.tan ((angle first + angle second) / 2) / c) := by
  let angle := fun label : Fin N => (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / N)
  let c := Real.tan (2 * (Real.pi / N))
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  change toyAffineCrossingTime X V first second =
    tau * (1 + Real.tan ((angle first + angle second) / 2) / c)
  have hvelocity : V first ≠ V second :=
    fun h => hne (toy_polygon_velocity_injective N heven hsize tau htau h)
  have hc : c ≠ 0 := by
    intro hz
    apply hvelocity
    simp only [V, hz, zero_div, zero_mul]
  have hcos : Real.cos ((angle first + angle second) / 2) ≠ 0 :=
    toy_polygon_mean_cos_ne_zero N heven (by omega) first second hne
  exact ((toyAffineCrossingTime_eq_iff X V first second hvelocity _).mpr
    (toy_polygon_ghost_crossing (angle first) (angle second) tau c htau.ne' hc hcos)).symm

/-- At arbitrary real time, these original polygon coordinates coincide
exactly at their displayed crossing time. Distinct original labels and the
even-polygon hypotheses discharge all denominator and uniqueness conditions. -/
theorem toy_polygon_crossing_iff (N : ℕ) (heven : Even N) (hsize : 6 ≤ N)
    (tau : ℝ) (htau : 0 < tau) (first second : Fin N) (hne : first ≠ second)
    (time : ℝ) :
    let angle := fun label : Fin N => (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / N)
    let c := Real.tan (2 * (Real.pi / N))
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    X first + time * V first = X second + time * V second ↔
      time = tau * (1 + Real.tan ((angle first + angle second) / 2) / c) := by
  let angle := fun label : Fin N => (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / N)
  let c := Real.tan (2 * (Real.pi / N))
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  change X first + time * V first = X second + time * V second ↔
    time = tau * (1 + Real.tan ((angle first + angle second) / 2) / c)
  have hvelocity : V first ≠ V second :=
    fun h => hne (toy_polygon_velocity_injective N heven hsize tau htau h)
  have htime : toyAffineCrossingTime X V first second =
      tau * (1 + Real.tan ((angle first + angle second) / 2) / c) :=
    toy_polygon_crossingTime_eq N heven hsize tau htau first second hne
  rw [← htime]
  exact (toyAffineCrossingTime_eq_iff X V first second hvelocity time).symm

end Boltzmann.Molecule
