module

public import Boltzmann.Molecule.Cutting.ToyPolygonWindow

/-!
# Strict chronological order and layer location of the four polygon times

The four explicit mean angles determine four original scalar time values.
Their strict order and their positions relative to zero, tau and twice tau
are proved for each finite group index. No native atom order, perturbed
rank preservation or molecule reduction is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private theorem toy_group_angle_bounds (m : ℕ) (hm : 2 ≤ m) (group : Fin 4) :
    0 < Real.pi / (2 * m + 2) ∧
      2 * (Real.pi / (2 * m + 2)) < Real.pi / 2 ∧
      -(2 * (Real.pi / (2 * m + 2))) <
          ((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2)) ∧
        ((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2)) <
          2 * (Real.pi / (2 * m + 2)) := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  have hden : (0 : ℝ) < 2 * m + 2 := by positivity
  have ha : 0 < alpha := div_pos Real.pi_pos hden
  have hs : (2 * (m : ℝ) + 2) * alpha = Real.pi := by dsimp [alpha]; field_simp
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hgzero : (0 : ℝ) ≤ group.val := by positivity
  have hgle : (group.val : ℝ) ≤ 3 := by exact_mod_cast (show group.val ≤ 3 by omega)
  change 0 < alpha ∧ 2 * alpha < Real.pi / 2 ∧
    -(2 * alpha) < ((group.val : ℝ) - 3 / 2) * alpha ∧
      ((group.val : ℝ) - 3 / 2) * alpha < 2 * alpha
  refine ⟨ha, ?_, ?_, ?_⟩ <;> nlinarith

private theorem toy_group_tangent_lt (alpha : ℝ) (_ha : 0 < alpha)
    (habound : 2 * alpha < Real.pi / 2) {x y : ℝ}
    (hx : -(2 * alpha) ≤ x) (hy : y ≤ 2 * alpha) (hxy : x < y) :
    Real.tan x < Real.tan y :=
  Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy

/-- The four explicit polygon group times are strictly chronological. -/
theorem toy_polygon_group_times_strictMono (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    StrictMono (fun group : Fin 4 => tau *
      (1 + Real.tan (((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2))) /
        Real.tan (2 * (Real.pi / (2 * m + 2))))) := by
  intro first second horder
  obtain ⟨ha, habound, hfirst, _⟩ := toy_group_angle_bounds m hm first
  obtain ⟨_, _, _, hsecond⟩ := toy_group_angle_bounds m hm second
  have hc := Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos (by norm_num) ha) habound
  have hcast : (first.val : ℝ) < second.val := by exact_mod_cast horder
  have hangle : ((first.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2)) <
      ((second.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2)) :=
    mul_lt_mul_of_pos_right (sub_lt_sub_right hcast _) ha
  have htan := toy_group_tangent_lt _ ha habound hfirst.le hsecond.le hangle
  apply mul_lt_mul_of_pos_left _ htau
  linarith [div_lt_div_of_pos_right htan hc]

/-- Every group time lies strictly inside the original two-layer window. -/
theorem toy_polygon_group_time_mem_Ioo (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4) :
    tau * (1 + Real.tan (((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2))) /
      Real.tan (2 * (Real.pi / (2 * m + 2)))) ∈ Set.Ioo 0 (2 * tau) := by
  obtain ⟨ha, habound, hlow, hhigh⟩ := toy_group_angle_bounds m hm group
  have hc := Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos (by norm_num) ha) habound
  have hleft := toy_group_tangent_lt _ ha habound le_rfl hhigh.le hlow
  have hright := toy_group_tangent_lt _ ha habound hlow.le le_rfl hhigh
  rw [Real.tan_neg] at hleft
  have hdivlo : -1 < Real.tan (((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2))) /
      Real.tan (2 * (Real.pi / (2 * m + 2))) := by
    apply (lt_div_iff₀ hc).mpr
    simpa only [neg_one_mul] using hleft
  have hdivhi : Real.tan (((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2))) /
      Real.tan (2 * (Real.pi / (2 * m + 2))) < 1 := by
    exact (div_lt_one hc).mpr hright
  constructor
  · exact mul_pos htau (by linarith)
  · nlinarith [mul_lt_mul_of_pos_left hdivhi htau]

/-- The first two explicit groups are strictly below the original layer
boundary tau, and the last two strictly above it. No group hits the boundary. -/
theorem toy_polygon_group_time_layer (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (group : Fin 4) :
    let time := tau *
      (1 + Real.tan (((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2))) /
        Real.tan (2 * (Real.pi / (2 * m + 2))))
    (time < tau ↔ group.val < 2) ∧ (tau < time ↔ 2 ≤ group.val) := by
  obtain ⟨ha, habound, hlow, hhigh⟩ := toy_group_angle_bounds m hm group
  have hc := Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos (by norm_num) ha) habound
  by_cases hg : group.val < 2
  · have hgle : (group.val : ℝ) ≤ 1 := by exact_mod_cast (show group.val ≤ 1 by omega)
    have hangle : ((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) ha
    have htan := toy_group_tangent_lt _ ha habound hlow.le (by positivity) hangle
    rw [Real.tan_zero] at htan
    have hdiv := div_neg_of_neg_of_pos htan hc
    have htime : tau * (1 + Real.tan (((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2))) /
        Real.tan (2 * (Real.pi / (2 * m + 2)))) < tau := by
      nlinarith [mul_neg_of_pos_of_neg htau hdiv]
    exact ⟨iff_of_true htime hg, iff_of_false (not_lt_of_ge htime.le) (by omega)⟩
  · have hgge : (2 : ℝ) ≤ group.val := by exact_mod_cast (show 2 ≤ group.val by omega)
    have hangle : 0 < ((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2)) :=
      mul_pos (by linarith) ha
    have htan := toy_group_tangent_lt _ ha habound (by linarith) hhigh.le hangle
    rw [Real.tan_zero] at htan
    have hdiv := div_pos htan hc
    have htime : tau < tau * (1 + Real.tan (((group.val : ℝ) - 3 / 2) * (Real.pi / (2 * m + 2))) /
        Real.tan (2 * (Real.pi / (2 * m + 2)))) := by
      nlinarith [mul_pos htau hdiv]
    exact ⟨iff_of_false (not_lt_of_ge htime.le) hg, iff_of_true htime (by omega)⟩

end Boltzmann.Molecule
