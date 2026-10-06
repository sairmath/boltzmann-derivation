module

public import Boltzmann.Molecule.Cutting.ToyPolygonPairHeight
public import Boltzmann.Molecule.Cutting.ToyPolygonGroupTimes

/-!
# Original coordinates and pair times in their explicit polygon group

Every original label can be evaluated at the displayed group time. The
actual pair formulas give the precise mean angle, including the possible
pi shift caused by the second label's modular wrap. Its original affine
crossing time is consequently exactly that group time. The velocity-sum
coefficient is expressed in the same principal group angle, with its sign
retained. No sorting-rank or perturbation-preservation conclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private theorem toy_polygon_group_positive_cos_tan (m : ℕ) (hm : 2 ≤ m)
    (group : Fin 4) :
    0 < Real.cos (((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2))) ∧
      0 < Real.tan (2 * (Real.pi / (2 * m + 2))) := by
  let atom : Fin (2 * m + 1) := ⟨group.val % 2, by omega⟩
  have hp : atom.val % 2 = group.val % 2 := Nat.mod_mod _ _
  have hheight := toyPolygonPair_crossing_height m hm group atom hp 1 (by norm_num)
  refine ⟨hheight.1, ?_⟩
  have hN : (0 : ℝ) < 2 * m + 2 := by positivity
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos (by norm_num) (div_pos Real.pi_pos hN))
  rw [← mul_div_assoc, div_lt_iff₀ hN]
  nlinarith [Real.pi_pos]

/-- Evaluate any original polygon label at the displayed group time,
including the unmatched labels of an odd group. -/
theorem toy_polygon_coordinate_at_group_time (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4) (label : Fin (2 * m + 2)) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    let angle := fun i : Fin (2 * m + 2) => (2 * (i.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun i => Real.cos (angle i) - c * Real.sin (angle i)
    let V := fun i => (c / tau) * Real.sin (angle i)
    X label + (tau * (1 + Real.tan beta / c)) * V label =
      Real.cos (angle label - beta) / Real.cos beta := by
  obtain ⟨hcos, hc⟩ := toy_polygon_group_positive_cos_tan m hm group
  dsimp only
  generalize Real.tan (2 * (Real.pi / (2 * (m : ℝ) + 2))) = c at hc ⊢
  generalize ((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * (m : ℝ) + 2)) = beta at hcos ⊢
  generalize (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / (2 * (m : ℝ) + 2)) = theta
  rw [Real.cos_sub, Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- The mean angle of the actual original pair is the principal group
angle, plus pi precisely when the actual second-label formula does not wrap. -/
theorem toyPolygonPair_mean_angle (m : ℕ) (group : Fin 4)
    (atom : Fin (2 * m + 1)) (hparity : atom.val % 2 = group.val % 2) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    let angle := fun i : Fin (2 * m + 2) => (2 * (i.val : ℝ) - 1 / 2) * alpha
    (angle (toyPolygonPairFirst m group atom) + angle (toyPolygonPairSecond m group atom)) / 2 =
      beta + if m + 1 + (group.val + 1) / 2 + atom.val / 2 < 2 * m + 2
        then Real.pi else 0 := by
  have hfirst := toyPolygonPair_first_angle m group atom hparity
  have hsecond := toyPolygonPair_second_angle m group atom hparity
  dsimp only
  split_ifs at hsecond ⊢ <;> linarith

/-- Each same-parity original atom's explicit pair crosses at the exact
chronological group time, rather than merely somewhere in that group window. -/
theorem toyPolygonPair_crossingTime_eq_group (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4) (atom : Fin (2 * m + 1))
    (hparity : atom.val % 2 = group.val % 2) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    let angle := fun i : Fin (2 * m + 2) => (2 * (i.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun i => Real.cos (angle i) - c * Real.sin (angle i)
    let V := fun i => (c / tau) * Real.sin (angle i)
    toyAffineCrossingTime X V (toyPolygonPairFirst m group atom)
        (toyPolygonPairSecond m group atom) = tau * (1 + Real.tan beta / c) := by
  have htime := toy_polygon_crossingTime_eq (2 * m + 2) ⟨m + 1, by omega⟩ (by omega)
    tau htau (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom)
    (toyPolygonPair_ne m group atom hparity)
  dsimp only at htime ⊢
  push_cast at htime
  rw [toyPolygonPair_mean_angle m group atom hparity] at htime
  split_ifs at htime <;> simpa only [Real.tan_add_pi, add_zero] using htime

/-- The sum of the original pair's velocities uses the exact signed
coefficient of its principal group and the same actual crossing height. -/
theorem toyPolygonPair_velocity_sum_group (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4) (atom : Fin (2 * m + 1))
    (hparity : atom.val % 2 = group.val % 2) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    let angle := fun i : Fin (2 * m + 2) => (2 * (i.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun i => Real.cos (angle i) - c * Real.sin (angle i)
    let V := fun i => (c / tau) * Real.sin (angle i)
    let first := toyPolygonPairFirst m group atom
    let second := toyPolygonPairSecond m group atom
    V first + V second = (2 * c / tau) * Real.sin beta * Real.cos beta *
      (X first + toyAffineCrossingTime X V first second * V first) := by
  have hsum := toy_polygon_velocity_sum_eq_height (2 * m + 2) ⟨m + 1, by omega⟩
    (by omega) tau htau (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom)
    (toyPolygonPair_ne m group atom hparity)
  dsimp only at hsum ⊢
  push_cast at hsum
  rw [toyPolygonPair_mean_angle m group atom hparity] at hsum
  split_ifs at hsum
  · simpa only [Real.sin_add_pi, Real.cos_add_pi, mul_neg, neg_mul, neg_neg] using hsum
  · simpa only [add_zero] using hsum

end Boltzmann.Molecule
