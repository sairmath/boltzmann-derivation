module

public import Boltzmann.Molecule.Cutting.ToyPolygonPairGroup
public import Boltzmann.Molecule.Cutting.ToyPolygonPairOrder

/-!
# Signed velocity sums and separation of actual within-group pair times

The coefficient relating each original pair's velocity sum to its crossing
height is negative in the first two groups and positive in the last two.
The proved height order therefore orders the actual velocity sums. The
existing quadratic intercept perturbation gives strict orders of the same
original pairs' crossing times, and hence separates every two distinct
same-parity atom indices within a group. No cross-group stability, physical
rank assignment or trajectory correspondence is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- The actual group coefficient has the sign of its nonzero principal
angle. Its sign and nonvanishing are conclusions, not additional inputs. -/
theorem toy_polygon_group_coefficient_sign (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4) :
    let alpha := Real.pi / (2 * m + 2)
    let beta := ((group.val : ℝ) - 3 / 2) * alpha
    let coefficient := (2 * Real.tan (2 * alpha) / tau) * Real.sin beta * Real.cos beta
    (coefficient < 0 ↔ group.val < 2) ∧
      (0 < coefficient ↔ 2 ≤ group.val) ∧ coefficient ≠ 0 := by
  let alpha := Real.pi / (2 * m + 2)
  let beta := ((group.val : ℝ) - 3 / 2) * alpha
  have hden : (0 : ℝ) < 2 * m + 2 := by positivity
  have ha : 0 < alpha := div_pos Real.pi_pos hden
  have hscale : (2 * (m : ℝ) + 2) * alpha = Real.pi := by dsimp [alpha]; field_simp
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsmall : 2 * alpha < Real.pi / 2 := by nlinarith
  have hc : 0 < Real.tan (2 * alpha) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) hsmall
  let atom : Fin (2 * m + 1) := ⟨group.val % 2, by omega⟩
  have hp : atom.val % 2 = group.val % 2 := Nat.mod_mod _ _
  have hcos := (toyPolygonPair_crossing_height m hm group atom hp tau htau).1
  change 0 < Real.cos beta at hcos
  have hfactor : 0 < 2 * Real.tan (2 * alpha) / tau := div_pos (by positivity) htau
  have hg0 : (0 : ℝ) ≤ group.val := by positivity
  have hg3 : (group.val : ℝ) ≤ 3 := by exact_mod_cast (show group.val ≤ 3 from by omega)
  have hlow : -(2 * alpha) < beta := by
    have := mul_nonneg hg0 ha.le
    dsimp [beta]
    nlinarith
  have hhigh : beta < 2 * alpha := by
    have := mul_le_mul_of_nonneg_right hg3 ha.le
    dsimp [beta]
    nlinarith
  change (_ < 0 ↔ group.val < 2) ∧ (0 < _ ↔ 2 ≤ group.val) ∧ _ ≠ 0
  by_cases hg : group.val < 2
  · have hg1 : (group.val : ℝ) ≤ 1 := by exact_mod_cast (show group.val ≤ 1 by omega)
    have hbeta : beta < 0 := mul_neg_of_neg_of_pos (by linarith) ha
    have hsin : Real.sin beta < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt hbeta (by linarith [Real.pi_pos])
    have hsign : (2 * Real.tan (2 * alpha) / tau) * Real.sin beta * Real.cos beta < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hfactor hsin) hcos
    exact ⟨iff_of_true hsign hg, iff_of_false (not_lt_of_ge hsign.le) (by omega), hsign.ne⟩
  · have hg2 : (2 : ℝ) ≤ group.val := by exact_mod_cast (show 2 ≤ group.val by omega)
    have hbeta : 0 < beta := mul_pos (by linarith) ha
    have hsin : 0 < Real.sin beta :=
      Real.sin_pos_of_pos_of_lt_pi hbeta (by linarith [Real.pi_pos])
    have hsign : 0 < (2 * Real.tan (2 * alpha) / tau) * Real.sin beta * Real.cos beta :=
      mul_pos (mul_pos hfactor hsin) hcos
    exact ⟨iff_of_false (not_lt_of_ge hsign.le) hg, iff_of_true hsign (by omega), hsign.ne'⟩

/-- The actual pair velocity sums decrease with the original atom index
in the first two groups, and increase in the last two groups. -/
theorem toyPolygonPair_velocity_sum_order (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4)
    (firstAtom secondAtom : Fin (2 * m + 1))
    (hfirst : firstAtom.val % 2 = group.val % 2)
    (hsecond : secondAtom.val % 2 = group.val % 2) (horder : firstAtom < secondAtom) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let V := fun label => (Real.tan (2 * alpha) / tau) * Real.sin (angle label)
    let firstSum := V (toyPolygonPairFirst m group firstAtom) +
      V (toyPolygonPairSecond m group firstAtom)
    let secondSum := V (toyPolygonPairFirst m group secondAtom) +
      V (toyPolygonPairSecond m group secondAtom)
    (group.val < 2 → secondSum < firstSum) ∧
      (2 ≤ group.val → firstSum < secondSum) := by
  have hheight := toyPolygonPair_crossing_height_lt m hm group firstAtom secondAtom
    hfirst hsecond horder tau htau
  have hsumFirst := toyPolygonPair_velocity_sum_group m hm tau htau group firstAtom hfirst
  have hsumSecond := toyPolygonPair_velocity_sum_group m hm tau htau group secondAtom hsecond
  have hsign := toy_polygon_group_coefficient_sign m hm tau htau group
  dsimp only at hheight hsumFirst hsumSecond hsign ⊢
  rw [hsumFirst, hsumSecond]
  exact ⟨fun hg => mul_lt_mul_of_neg_left hheight (hsign.1.mpr hg),
    fun hg => mul_lt_mul_of_pos_left hheight (hsign.2.1.mpr hg)⟩

/-- Positive quadratic intercept perturbations separate same-group pairs
in increasing atom order in the first two groups and decreasing order in the last two.
The statement is about their exact perturbed crossing times; it does not
claim those times remain in the original windows for arbitrary eta. -/
theorem toyPolygonPair_quadratic_crossing_order (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (eta : ℝ) (heta : 0 < eta) (group : Fin 4)
    (firstAtom secondAtom : Fin (2 * m + 1))
    (hfirst : firstAtom.val % 2 = group.val % 2)
    (hsecond : secondAtom.val % 2 = group.val % 2) (horder : firstAtom < secondAtom) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let firstTime := toyAffineCrossingTime (fun label => X label + eta * V label ^ 2) V
      (toyPolygonPairFirst m group firstAtom) (toyPolygonPairSecond m group firstAtom)
    let secondTime := toyAffineCrossingTime (fun label => X label + eta * V label ^ 2) V
      (toyPolygonPairFirst m group secondAtom) (toyPolygonPairSecond m group secondAtom)
    (group.val < 2 → firstTime < secondTime) ∧
      (2 ≤ group.val → secondTime < firstTime) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  have hV : Function.Injective V := by
    have h := toy_polygon_velocity_injective (2 * m + 2) ⟨m + 1, by omega⟩ (by omega) tau htau
    push_cast at h
    exact h
  have hvFirst : V (toyPolygonPairFirst m group firstAtom) ≠
      V (toyPolygonPairSecond m group firstAtom) :=
    fun h => toyPolygonPair_ne m group firstAtom hfirst (hV h)
  have hvSecond : V (toyPolygonPairFirst m group secondAtom) ≠
      V (toyPolygonPairSecond m group secondAtom) :=
    fun h => toyPolygonPair_ne m group secondAtom hsecond (hV h)
  have hshiftFirst := toyAffineCrossingTime_quadratic_shift X V
    (toyPolygonPairFirst m group firstAtom) (toyPolygonPairSecond m group firstAtom) hvFirst eta
  have hshiftSecond := toyAffineCrossingTime_quadratic_shift X V
    (toyPolygonPairFirst m group secondAtom) (toyPolygonPairSecond m group secondAtom) hvSecond eta
  have htimeFirst := toyPolygonPair_crossingTime_eq_group m hm tau htau group firstAtom hfirst
  have htimeSecond := toyPolygonPair_crossingTime_eq_group m hm tau htau group secondAtom hsecond
  have hsum := toyPolygonPair_velocity_sum_order m hm tau htau group firstAtom secondAtom
    hfirst hsecond horder
  dsimp only at htimeFirst htimeSecond hsum ⊢
  change toyAffineCrossingTime X V _ _ = _ at htimeFirst htimeSecond
  change (_ < 2 → toyAffineCrossingTime (fun label => X label + eta * V label ^ 2) V _ _ <
    toyAffineCrossingTime (fun label => X label + eta * V label ^ 2) V _ _) ∧
    (2 ≤ _ → toyAffineCrossingTime (fun label => X label + eta * V label ^ 2) V _ _ <
    toyAffineCrossingTime (fun label => X label + eta * V label ^ 2) V _ _)
  rw [hshiftFirst, hshiftSecond, htimeFirst, htimeSecond]
  constructor
  · intro hg
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (hsum.1 hg) heta) _
  · intro hg
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (hsum.2 hg) heta) _

/-- Every two distinct original same-parity atom indices have different
actual quadratic-perturbed pair times, for every positive perturbation. -/
theorem toyPolygonPair_quadratic_crossing_ne (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (eta : ℝ) (heta : 0 < eta) (group : Fin 4)
    (firstAtom secondAtom : Fin (2 * m + 1))
    (hfirst : firstAtom.val % 2 = group.val % 2)
    (hsecond : secondAtom.val % 2 = group.val % 2) (hne : firstAtom ≠ secondAtom) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    toyAffineCrossingTime (fun label => X label + eta * V label ^ 2) V
        (toyPolygonPairFirst m group firstAtom) (toyPolygonPairSecond m group firstAtom) ≠
      toyAffineCrossingTime (fun label => X label + eta * V label ^ 2) V
        (toyPolygonPairFirst m group secondAtom) (toyPolygonPairSecond m group secondAtom) := by
  rcases lt_or_gt_of_ne hne with horder | horder
  · have h := toyPolygonPair_quadratic_crossing_order m hm tau htau eta heta group
      firstAtom secondAtom hfirst hsecond horder
    by_cases hg : group.val < 2
    · exact (h.1 hg).ne
    · exact (h.2 (by omega)).ne'
  · have h := toyPolygonPair_quadratic_crossing_order m hm tau htau eta heta group
      secondAtom firstAtom hsecond hfirst horder
    by_cases hg : group.val < 2
    · exact (h.1 hg).ne'
    · exact (h.2 (by omega)).ne

end Boltzmann.Molecule
