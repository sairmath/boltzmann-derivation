module

public import Boltzmann.Molecule.Cutting.ToyPolygonTimes

/-!
# Exact crossing heights and velocity sums on the original polygon labels

These identities evaluate the original affine coordinates at their actual
original-pair crossing time. The mean-angle cosine is proved nonzero by the
existing original-label result. The velocity sum is proportional to this
same crossing height, with its precise signed coefficient. No height order,
rank correspondence or separation of perturbed events is assumed or proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private theorem toy_polygon_height_algebra (theta beta tau c : ℝ)
    (htau : tau ≠ 0) (hc : c ≠ 0) (hcos : Real.cos beta ≠ 0) :
    (Real.cos theta - c * Real.sin theta) +
        (tau * (1 + Real.tan beta / c)) * ((c / tau) * Real.sin theta) =
      Real.cos (theta - beta) / Real.cos beta := by
  rw [Real.cos_sub, Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- The common scalar crossing height of the original polygon pair is the
exact cosine ratio, with all denominator conditions derived from its labels. -/
theorem toy_polygon_crossing_height (N : ℕ) (heven : Even N) (hsize : 6 ≤ N)
    (tau : ℝ) (htau : 0 < tau) (first second : Fin N) (hne : first ≠ second) :
    let angle := fun label : Fin N => (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / N)
    let c := Real.tan (2 * (Real.pi / N))
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    X first + toyAffineCrossingTime X V first second * V first =
      Real.cos ((angle first - angle second) / 2) /
        Real.cos ((angle first + angle second) / 2) := by
  let angle := fun label : Fin N => (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / N)
  let c := Real.tan (2 * (Real.pi / N))
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  change X first + toyAffineCrossingTime X V first second * V first = _
  have hvelocity : V first ≠ V second :=
    fun h => hne (toy_polygon_velocity_injective N heven hsize tau htau h)
  have hc : c ≠ 0 := by
    intro hz
    apply hvelocity
    simp only [V, hz, zero_div, zero_mul]
  have hcos : Real.cos ((angle first + angle second) / 2) ≠ 0 :=
    toy_polygon_mean_cos_ne_zero N heven (by omega) first second hne
  have htime : toyAffineCrossingTime X V first second =
      tau * (1 + Real.tan ((angle first + angle second) / 2) / c) :=
    toy_polygon_crossingTime_eq N heven hsize tau htau first second hne
  rw [htime]
  have hheight := toy_polygon_height_algebra (angle first)
    ((angle first + angle second) / 2) tau c htau.ne' hc hcos
  have hangle : angle first - (angle first + angle second) / 2 =
      (angle first - angle second) / 2 := by ring
  rw [hangle] at hheight
  exact hheight

/-- The sum of the same original pair's velocities is its actual crossing
height times the precise signed mean-angle coefficient. -/
theorem toy_polygon_velocity_sum_eq_height (N : ℕ) (heven : Even N) (hsize : 6 ≤ N)
    (tau : ℝ) (htau : 0 < tau) (first second : Fin N) (hne : first ≠ second) :
    let angle := fun label : Fin N => (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / N)
    let c := Real.tan (2 * (Real.pi / N))
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    V first + V second =
      (2 * c / tau) * Real.sin ((angle first + angle second) / 2) *
        Real.cos ((angle first + angle second) / 2) *
          (X first + toyAffineCrossingTime X V first second * V first) := by
  let angle := fun label : Fin N => (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / N)
  let c := Real.tan (2 * (Real.pi / N))
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  change V first + V second =
    (2 * c / tau) * Real.sin ((angle first + angle second) / 2) *
      Real.cos ((angle first + angle second) / 2) *
        (X first + toyAffineCrossingTime X V first second * V first)
  have hheight : X first + toyAffineCrossingTime X V first second * V first =
      Real.cos ((angle first - angle second) / 2) /
        Real.cos ((angle first + angle second) / 2) :=
    toy_polygon_crossing_height N heven hsize tau htau first second hne
  have hcos : Real.cos ((angle first + angle second) / 2) ≠ 0 :=
    toy_polygon_mean_cos_ne_zero N heven (by omega) first second hne
  rw [hheight]
  change (c / tau) * Real.sin (angle first) + (c / tau) * Real.sin (angle second) = _
  rw [← mul_add, Real.sin_add_sin]
  field_simp

end Boltzmann.Molecule
