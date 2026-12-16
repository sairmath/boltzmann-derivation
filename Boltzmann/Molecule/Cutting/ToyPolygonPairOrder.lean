module

public import Boltzmann.Molecule.Cutting.ToyPolygonPairHeight

/-!
# Height order of the actual original polygon pairs

For one fixed group, increasing the original native atom index strictly
increases the height at that pair's actual affine crossing. Every such
height also lies strictly between the two extreme cosine heights. The
proofs use the explicit original pair-height formula and the original atom
bounds. No physical rank correspondence or height ordering is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private theorem toyPolygonPair_native_angle_mem (m : ℕ) (atom : Fin (2 * m + 1)) :
    (2 * (m : ℝ) + 1 - atom.val) * (Real.pi / (2 * m + 2)) ∈ Set.Ioo 0 Real.pi := by
  have hN : (0 : ℝ) < 2 * m + 2 := by positivity
  have halpha : 0 < Real.pi / (2 * m + 2) := div_pos Real.pi_pos hN
  have hatom : (atom.val : ℝ) ≤ 2 * m := by
    exact_mod_cast (show atom.val ≤ 2 * m by have := atom.isLt; omega)
  have hatom0 : (0 : ℝ) ≤ atom.val := by positivity
  have hscale : (2 * (m : ℝ) + 2) * (Real.pi / (2 * m + 2)) = Real.pi := by
    field_simp
  constructor
  · exact mul_pos (by linarith) halpha
  · calc
      _ < (2 * (m : ℝ) + 2) * (Real.pi / (2 * m + 2)) :=
        mul_lt_mul_of_pos_right (by linarith) halpha
      _ = Real.pi := hscale

/-- In the same group and parity, increasing the original native atom
index strictly increases the height at its own actual pair crossing. -/
theorem toyPolygonPair_crossing_height_lt (m : ℕ) (hm : 2 ≤ m)
    (group : Fin 4) (firstAtom secondAtom : Fin (2 * m + 1))
    (hfirst : firstAtom.val % 2 = group.val % 2)
    (hsecond : secondAtom.val % 2 = group.val % 2) (horder : firstAtom < secondAtom)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let first := toyPolygonPairFirst m group firstAtom
    let second := toyPolygonPairSecond m group firstAtom
    let nextFirst := toyPolygonPairFirst m group secondAtom
    let nextSecond := toyPolygonPairSecond m group secondAtom
    X first + toyAffineCrossingTime X V first second * V first <
      X nextFirst + toyAffineCrossingTime X V nextFirst nextSecond * V nextFirst := by
  dsimp only
  rw [(toyPolygonPair_crossing_height m hm group firstAtom hfirst tau htau).2,
    (toyPolygonPair_crossing_height m hm group secondAtom hsecond tau htau).2]
  apply div_lt_div_of_pos_right _
    (toyPolygonPair_crossing_height m hm group firstAtom hfirst tau htau).1
  have horderReal : (firstAtom.val : ℝ) < secondAtom.val := by
    exact_mod_cast (show firstAtom.val < secondAtom.val from horder)
  have halpha : 0 < Real.pi / (2 * m + 2) := div_pos Real.pi_pos (by positivity)
  have hangle :
      (2 * (m : ℝ) + 1 - secondAtom.val) * (Real.pi / (2 * m + 2)) <
        (2 * (m : ℝ) + 1 - firstAtom.val) * (Real.pi / (2 * m + 2)) :=
    mul_lt_mul_of_pos_right (by linarith) halpha
  exact Real.strictAntiOn_cos
    (Set.Ioo_subset_Icc_self (toyPolygonPair_native_angle_mem m secondAtom))
    (Set.Ioo_subset_Icc_self (toyPolygonPair_native_angle_mem m firstAtom)) hangle

/-- The actual pair crossing height lies strictly inside the two extreme
cosine heights. This does not identify any additional original label with
either extreme. -/
theorem toyPolygonPair_crossing_height_bounds (m : ℕ) (hm : 2 ≤ m)
    (group : Fin 4) (atom : Fin (2 * m + 1))
    (hparity : atom.val % 2 = group.val % 2) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let first := toyPolygonPairFirst m group atom
    let second := toyPolygonPairSecond m group atom
    (-1 : ℝ) / Real.cos beta < X first + toyAffineCrossingTime X V first second * V first ∧
      X first + toyAffineCrossingTime X V first second * V first < 1 / Real.cos beta := by
  dsimp only
  rw [(toyPolygonPair_crossing_height m hm group atom hparity tau htau).2]
  have hcos := (toyPolygonPair_crossing_height m hm group atom hparity tau htau).1
  have hangle := toyPolygonPair_native_angle_mem m atom
  constructor
  · apply div_lt_div_of_pos_right _ hcos
    simpa only [Real.cos_pi] using
      Real.cos_lt_cos_of_nonneg_of_le_pi hangle.1.le (le_refl Real.pi) hangle.2
  · apply div_lt_div_of_pos_right _ hcos
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hangle.2.le hangle.1

end Boltzmann.Molecule
