module

public import Boltzmann.Molecule.Cutting.ToyPolygonHeight
public import Boltzmann.Molecule.Cutting.ToyPolygonEventPairs

/-!
# Heights of the explicit original polygon pairs

The original native atom index and its group parity determine the two
original labels. Their angle identities retain the second label's actual
modular wrap. The resulting height and velocity difference are evaluated
on the existing affine crossing, without a physical rank assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- The first original label has the literal unwrapped group-relative angle. -/
theorem toyPolygonPair_first_angle (m : ℕ) (group : Fin 4)
    (atom : Fin (2 * m + 1)) (hparity : atom.val % 2 = group.val % 2) :
    (2 * ((toyPolygonPairFirst m group atom).val : ℝ) - 1 / 2) *
        (Real.pi / (2 * m + 2)) -
      ((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2)) =
        (2 * (m : ℝ) + 1 - atom.val) * (Real.pi / (2 * m + 2)) := by
  have hhalf := toyPolygonPairFirst_add_half m group atom
  have hindex : 2 * (toyPolygonPairFirst m group atom).val + atom.val =
      2 * m + group.val := by omega
  have hreal : 2 * ((toyPolygonPairFirst m group atom).val : ℝ) + atom.val =
      2 * (m : ℝ) + group.val := by exact_mod_cast hindex
  have hcoeff : 2 * ((toyPolygonPairFirst m group atom).val : ℝ) - 1 / 2 -
      ((group.val : ℝ) - 3 / 2) = 2 * (m : ℝ) + 1 - atom.val := by linarith
  rw [← sub_mul, hcoeff]

/-- The second original label has the opposite relative angle, with the
actual modular wrap explicitly recording whether a full turn is added. -/
theorem toyPolygonPair_second_angle (m : ℕ) (group : Fin 4)
    (atom : Fin (2 * m + 1)) (hparity : atom.val % 2 = group.val % 2) :
    (2 * ((toyPolygonPairSecond m group atom).val : ℝ) - 1 / 2) *
        (Real.pi / (2 * m + 2)) -
      ((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2)) =
        -(2 * (m : ℝ) + 1 - atom.val) * (Real.pi / (2 * m + 2)) +
          if m + 1 + (group.val + 1) / 2 + atom.val / 2 < 2 * m + 2
          then 2 * Real.pi else 0 := by
  let rawSecond := m + 1 + (group.val + 1) / 2 + atom.val / 2
  have hbound : rawSecond ≤ 2 * m + 2 := by
    dsimp [rawSecond]
    have := group.isLt
    have := atom.isLt
    omega
  have hindex : 2 * rawSecond = 2 * m + group.val + atom.val + 2 := by
    dsimp [rawSecond]
    omega
  have hreal : 2 * (rawSecond : ℝ) =
      2 * (m : ℝ) + group.val + atom.val + 2 := by exact_mod_cast hindex
  have hscale : (2 * (m : ℝ) + 2) * (Real.pi / (2 * m + 2)) = Real.pi := by
    field_simp
  change (2 * ((rawSecond % (2 * m + 2) : ℕ) : ℝ) - 1 / 2) *
        (Real.pi / (2 * m + 2)) -
      ((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2)) = _
  by_cases hwrap : rawSecond < 2 * m + 2
  · rw [ite_eq_left hwrap, Nat.mod_eq_of_lt hwrap]
    have hcoeff : 2 * (rawSecond : ℝ) - 1 / 2 - ((group.val : ℝ) - 3 / 2) =
        -(2 * (m : ℝ) + 1 - atom.val) + 2 * (2 * m + 2) := by linarith
    rw [← sub_mul, hcoeff, add_mul]
    have hturn : 2 * (2 * (m : ℝ) + 2) * (Real.pi / (2 * m + 2)) =
        2 * Real.pi := by rw [mul_assoc, hscale]
    rw [hturn]
  · have heq : rawSecond = 2 * m + 2 := by omega
    rw [ite_eq_right hwrap, heq, Nat.mod_self, Nat.cast_zero]
    have hreal' : 2 * (2 * (m : ℝ) + 2) =
        2 * (m : ℝ) + group.val + atom.val + 2 := by
      exact_mod_cast (show 2 * (2 * m + 2) = 2 * m + group.val + atom.val + 2 by omega)
    have hcoeff : 2 * (0 : ℝ) - 1 / 2 - ((group.val : ℝ) - 3 / 2) =
        -(2 * (m : ℝ) + 1 - atom.val) := by linarith
    rw [← sub_mul, hcoeff, add_zero]

private theorem toyPolygonPair_angle_ranges (m : ℕ) (hm : 2 ≤ m)
    (group : Fin 4) (atom : Fin (2 * m + 1)) :
    ((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2)) ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      (2 * (m : ℝ) + 1 - atom.val) * (Real.pi / (2 * m + 2)) ∈
        Set.Ioo 0 Real.pi := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  have hN : (0 : ℝ) < 2 * m + 2 := by positivity
  have ha : 0 < alpha := div_pos Real.pi_pos hN
  have hscale : (2 * (m : ℝ) + 2) * alpha = Real.pi := by
    dsimp [alpha]
    field_simp
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hgroup : (group.val : ℝ) ≤ 3 := by exact_mod_cast (show group.val ≤ 3 by omega)
  have hgroup0 : (0 : ℝ) ≤ group.val := by positivity
  have hatom : (atom.val : ℝ) ≤ 2 * m := by
    exact_mod_cast (show atom.val ≤ 2 * m by have := atom.isLt; omega)
  have hatom0 : (0 : ℝ) ≤ atom.val := by positivity
  have hsmall : (3 / 2 : ℝ) * alpha < Real.pi / 2 := by
    dsimp [alpha]
    rw [← mul_div_assoc, div_lt_iff₀ hN]
    nlinarith [Real.pi_pos]
  have hlow : (-(3 / 2) : ℝ) * alpha ≤ ((group.val : ℝ) - 3 / 2) * alpha :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  have hhigh : ((group.val : ℝ) - 3 / 2) * alpha ≤ (3 / 2 : ℝ) * alpha :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change -(Real.pi / 2) < ((group.val : ℝ) - 3 / 2) * alpha
    linarith
  · change ((group.val : ℝ) - 3 / 2) * alpha < Real.pi / 2
    linarith
  · change 0 < (2 * (m : ℝ) + 1 - atom.val) * alpha
    exact mul_pos (by linarith) ha
  · change (2 * (m : ℝ) + 1 - atom.val) * alpha < Real.pi
    rw [← hscale]
    exact mul_lt_mul_of_pos_right (by linarith) ha

/-- The height at the actual original pair crossing uses the native atom's
literal cosine coordinate and the principal group's positive cosine. -/
theorem toyPolygonPair_crossing_height (m : ℕ) (hm : 2 ≤ m)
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
    0 < Real.cos beta ∧
      X first + toyAffineCrossingTime X V first second * V first =
        Real.cos ((2 * (m : ℝ) + 1 - atom.val) * alpha) / Real.cos beta := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let beta := ((group.val : ℝ) - 3 / 2) * alpha
  let delta := (2 * (m : ℝ) + 1 - atom.val) * alpha
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let first := toyPolygonPairFirst m group atom
  let second := toyPolygonPairSecond m group atom
  change 0 < Real.cos beta ∧ X first + toyAffineCrossingTime X V first second * V first =
    Real.cos delta / Real.cos beta
  refine ⟨Real.cos_pos_of_mem_Ioo (toyPolygonPair_angle_ranges m hm group atom).1, ?_⟩
  have hfirst : angle first - beta = delta := toyPolygonPair_first_angle m group atom hparity
  have hsecond : angle second - beta = -delta +
      if m + 1 + (group.val + 1) / 2 + atom.val / 2 < 2 * m + 2
      then 2 * Real.pi else 0 := by
    simpa only [neg_mul] using toyPolygonPair_second_angle m group atom hparity
  have hheight := toy_polygon_crossing_height (2 * m + 2) ⟨m + 1, by omega⟩
    (by omega) tau htau first second (toyPolygonPair_ne m group atom hparity)
  dsimp only at hheight
  push_cast at hheight
  change X first + toyAffineCrossingTime X V first second * V first =
    Real.cos ((angle first - angle second) / 2) /
      Real.cos ((angle first + angle second) / 2) at hheight
  rw [hheight]
  split_ifs at hsecond
  · have hmean : (angle first + angle second) / 2 = beta + Real.pi := by linarith
    have hdiff : (angle first - angle second) / 2 = delta - Real.pi := by linarith
    rw [hmean, hdiff, Real.cos_sub_pi, Real.cos_add_pi, neg_div_neg_eq]
  · have hmean : (angle first + angle second) / 2 = beta := by linarith
    have hdiff : (angle first - angle second) / 2 = delta := by linarith
    rw [hmean, hdiff]

/-- The same original pair has the exact positive velocity difference.
The principal cosine and the native atom's sine ranges are derived from
m, group, and atom bounds, not supplied as extra sign assumptions. -/
theorem toyPolygonPair_velocity_difference (m : ℕ) (hm : 2 ≤ m)
    (group : Fin 4) (atom : Fin (2 * m + 1))
    (hparity : atom.val % 2 = group.val % 2) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let first := toyPolygonPairFirst m group atom
    let second := toyPolygonPairSecond m group atom
    V first - V second = (2 * c / tau) * Real.cos beta *
        Real.sin ((2 * (m : ℝ) + 1 - atom.val) * alpha) ∧
      0 < V first - V second := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let beta := ((group.val : ℝ) - 3 / 2) * alpha
  let delta := (2 * (m : ℝ) + 1 - atom.val) * alpha
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let first := toyPolygonPairFirst m group atom
  let second := toyPolygonPairSecond m group atom
  change V first - V second = (2 * c / tau) * Real.cos beta * Real.sin delta ∧
    0 < V first - V second
  have hfirst : angle first - beta = delta := toyPolygonPair_first_angle m group atom hparity
  have hfirst' : angle first = beta + delta := by linarith
  have hsecond : angle second - beta = -delta +
      if m + 1 + (group.val + 1) / 2 + atom.val / 2 < 2 * m + 2
      then 2 * Real.pi else 0 := by
    simpa only [neg_mul] using toyPolygonPair_second_angle m group atom hparity
  have hsinsecond : Real.sin (angle second) = Real.sin (beta - delta) := by
    split_ifs at hsecond
    · have hangle : angle second = beta - delta + 2 * Real.pi := by linarith
      rw [hangle, Real.sin_add_two_pi]
    · have hangle : angle second = beta - delta := by linarith
      rw [hangle]
  have hdiff : V first - V second = (2 * c / tau) * Real.cos beta * Real.sin delta := by
    dsimp only [V]
    rw [hfirst', hsinsecond, Real.sin_add, Real.sin_sub]
    ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  have hranges := toyPolygonPair_angle_ranges m hm group atom
  have hcos : 0 < Real.cos beta := Real.cos_pos_of_mem_Ioo hranges.1
  have hsin : 0 < Real.sin delta := Real.sin_pos_of_mem_Ioo hranges.2
  have hN : (0 : ℝ) < 2 * m + 2 := by positivity
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < 2 * alpha := mul_pos (by norm_num) (div_pos Real.pi_pos hN)
  have habound : 2 * alpha < Real.pi / 2 := by
    dsimp [alpha]
    rw [← mul_div_assoc, div_lt_iff₀ hN]
    nlinarith [Real.pi_pos]
  have hc : 0 < c := Real.tan_pos_of_pos_of_lt_pi_div_two ha habound
  exact mul_pos (mul_pos (div_pos (mul_pos (by norm_num) hc) htau) hcos) hsin

end Boltzmann.Molecule
