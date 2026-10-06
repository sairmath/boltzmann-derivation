module

public import Boltzmann.Molecule.Cutting.ToyPolygonGroupTimes
public import Boltzmann.Molecule.Cutting.ToyAffinePerturbationOrder

/-!
# Original polygon window membership under a common small perturbation

No distinct original pair crosses at zero, the original layer boundary,
or the final time. The finite strict-comparison stability theorem then
preserves all three window memberships on one common closed interval of
perturbation parameters. Original pairs are retained pointwise, including
those outside the physical time window. No event, window or rank assertion
is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Every distinct original polygon pair avoids all three original time
boundaries, including pairs whose crossing is outside the two-layer window. -/
theorem toy_polygon_crossingTime_ne_boundaries (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (first second : Fin (2 * m + 2))
    (hne : first ≠ second) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let time := toyAffineCrossingTime X V first second
    time ≠ 0 ∧ time ≠ tau ∧ time ≠ 2 * tau := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let time := toyAffineCrossingTime X V first second
  change time ≠ 0 ∧ time ≠ tau ∧ time ≠ 2 * tau
  have hwindow : time ∈ Set.Icc 0 (2 * tau) ↔ time ∈ Set.Ioo 0 (2 * tau) :=
    (toy_polygon_crossingTime_mem_Icc_iff m hm tau htau first second hne).trans
      (toy_polygon_crossingTime_mem_Ioo_iff m hm tau htau first second hne).symm
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hmem : time ∈ Set.Icc 0 (2 * tau) := by rw [heq]; exact ⟨le_rfl, by positivity⟩
    have hlo := (hwindow.mp hmem).1
    rw [heq] at hlo
    exact (lt_irrefl _ hlo)
  · intro heq
    let residue : Fin (2 * m + 2) :=
      ⟨(first.val + second.val) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩
    let beta := toyPolygonPrincipalAngle m residue
    have hbeta := toyPolygonPrincipalAngle_mem_Ioo m hm residue
    have hN : (0 : ℝ) < 2 * m + 2 := by positivity
    have ha : 0 < alpha := div_pos Real.pi_pos hN
    have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hscale : 2 * alpha < Real.pi / 2 := by
      dsimp [alpha]
      rw [← mul_div_assoc, div_lt_iff₀ hN]
      nlinarith [Real.pi_pos]
    have hc : 0 < c := Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) hscale
    have htime : time = tau * (1 + Real.tan beta / c) :=
      toy_polygon_crossingTime_eq_principal m hm tau htau first second hne
    have hdiv : Real.tan beta / c = 0 := by rw [heq] at htime; nlinarith
    have htan : Real.tan beta = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hc.ne'
    have hzero : beta = 0 := Real.strictMonoOn_tan.injOn hbeta
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by simpa using htan)
    change toyPolygonPrincipalAngle m residue = 0 at hzero
    unfold toyPolygonPrincipalAngle at hzero
    split_ifs at hzero
    · have hcoeff : (residue.val : ℝ) - 1 / 2 = 0 :=
        (mul_eq_zero.mp hzero).resolve_right ha.ne'
      rcases Nat.eq_zero_or_pos residue.val with hz | hz
      · rw [hz, Nat.cast_zero] at hcoeff
        norm_num at hcoeff
      · have hzreal : (1 : ℝ) ≤ residue.val := by exact_mod_cast hz
        linarith
    · have hcoeff : (residue.val : ℝ) - 1 / 2 - (2 * m + 2) = 0 :=
        (mul_eq_zero.mp hzero).resolve_right ha.ne'
      have hrlt : (residue.val : ℝ) < 2 * m + 2 := by exact_mod_cast residue.isLt
      linarith
  · intro heq
    have hmem : time ∈ Set.Icc 0 (2 * tau) := by rw [heq]; exact ⟨by positivity, le_rfl⟩
    have hhi := (hwindow.mp hmem).2
    rw [heq] at hhi
    exact (lt_irrefl _ hhi)

private theorem toy_strict_boundary_comparisons {original perturbed boundary : ℝ}
    (hne : original ≠ boundary)
    (hlo : boundary < original → boundary < perturbed)
    (hhi : original < boundary → perturbed < boundary) :
    (boundary < perturbed ↔ boundary < original) ∧
      (perturbed < boundary ↔ original < boundary) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnew := hhi hlt
    exact ⟨iff_of_false (not_lt_of_ge hnew.le) (not_lt_of_ge hlt.le),
      iff_of_true hnew hlt⟩
  · have hnew := hlo hgt
    exact ⟨iff_of_true hnew hgt,
      iff_of_false (not_lt_of_ge hnew.le) (not_lt_of_ge hgt.le)⟩

/-- One positive perturbation bound simultaneously preserves the original
closed two-layer window and both strict one-layer windows for every distinct
original pair and every parameter in the same closed interval `[0, eta]`. -/
theorem toy_polygon_quadratic_window_stability (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let time := fun (u : ℝ) (first second : Fin (2 * m + 2)) =>
      toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta,
      ∀ first second : Fin (2 * m + 2), first ≠ second →
        (time u first second ∈ Set.Icc 0 (2 * tau) ↔
          toyAffineCrossingTime X V first second ∈ Set.Icc 0 (2 * tau)) ∧
        (time u first second ∈ Set.Ioo 0 tau ↔
          toyAffineCrossingTime X V first second ∈ Set.Ioo 0 tau) ∧
        (time u first second ∈ Set.Ioo tau (2 * tau) ↔
          toyAffineCrossingTime X V first second ∈ Set.Ioo tau (2 * tau)) := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let time := fun (u : ℝ) (first second : Fin (2 * m + 2)) =>
    toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second
  change ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta,
    ∀ first second : Fin (2 * m + 2), first ≠ second → _
  obtain ⟨firstBound, hfirstBound, hfirst⟩ := toyAffineCrossingTime_quadratic_order_stability X V 0 tau
  obtain ⟨secondBound, hsecondBound, hsecond⟩ :=
    toyAffineCrossingTime_quadratic_order_stability X V tau (2 * tau)
  refine ⟨min firstBound secondBound, lt_min hfirstBound hsecondBound, ?_⟩
  intro u hu first second hne
  have huFirst : u ∈ Set.Icc 0 firstBound := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huSecond : u ∈ Set.Icc 0 secondBound := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  have hf := hfirst u huFirst
  have hs := hsecond u huSecond
  have hneBoundary := toy_polygon_crossingTime_ne_boundaries m hm tau htau first second hne
  have hzero := toy_strict_boundary_comparisons hneBoundary.1
    (hf.2.1 first second) (hf.2.2.1 first second)
  have hmiddle := toy_strict_boundary_comparisons hneBoundary.2.1
    (hf.2.2.2.1 first second) (hf.2.2.2.2 first second)
  have hfinal := toy_strict_boundary_comparisons hneBoundary.2.2
    (hs.2.2.2.1 first second) (hs.2.2.2.2 first second)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_Icc, ← not_lt]
    rw [hzero.2, hfinal.1]
  · simp only [Set.mem_Ioo]
    rw [hzero.1, hmiddle.2]
  · simp only [Set.mem_Ioo]
    rw [hmiddle.1, hfinal.2]

end Boltzmann.Molecule
