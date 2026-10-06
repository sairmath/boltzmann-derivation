module

public import Boltzmann.Molecule.Cutting.ToyPolygonWindowPairs
public import Boltzmann.Molecule.Cutting.ToyPolygonPerturbationWindow
public import Boltzmann.Molecule.Cutting.ToyPolygonPairGroup

/-!
# A fixed early time before every original polygon event in the window

Half the first unperturbed group time is positive and lies below the
original layer boundary. One common small perturbation bound preserves
its strict separation from every original distinct-label pair whose
perturbed time is in the closed two-layer window. Both this time and the
bound are chosen without a sphere-diameter parameter.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Half the literal first group time stays strictly before every actual
original-pair event in the closed physical window, simultaneously for all
parameters in one positive closed perturbation interval. The original
labels, pair orientations and fixed time scale are retained. -/
theorem toy_polygon_fixed_early_time (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    0 < tStar ∧ tStar < tau ∧
      ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta,
        ∀ first second : Fin (2 * m + 2), first ≠ second →
          toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second ∈
              Set.Icc 0 (2 * tau) →
            tStar < toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let groupTime := fun group : Fin 4 =>
    tau * (1 + Real.tan (((group.val : ℝ) - 3 / 2) * alpha) / c)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  change 0 < tStar ∧ tStar < tau ∧ ∃ eta : ℝ, 0 < eta ∧
    ∀ u ∈ Set.Icc 0 eta, ∀ first second : Fin (2 * m + 2), first ≠ second → _
  have hfirstPositive : 0 < groupTime 0 :=
    (toy_polygon_group_time_mem_Ioo m hm tau htau 0).1
  have hfirstLayer : groupTime 0 < tau :=
    (toy_polygon_group_time_layer m hm tau htau 0).1.mpr (by decide)
  have htStar : 0 < tStar := by
    simpa [tStar, groupTime] using half_pos hfirstPositive
  have hbeforeFirst : tStar < groupTime 0 := by
    simpa [tStar, groupTime] using half_lt_self hfirstPositive
  refine ⟨htStar, hbeforeFirst.trans hfirstLayer, ?_⟩
  obtain ⟨windowBound, hwindowBound, hwindow⟩ :=
    toy_polygon_quadratic_window_stability m hm tau htau
  obtain ⟨orderBound, horderBound, horder⟩ :=
    toyAffineCrossingTime_quadratic_order_stability X V tStar (2 * tau)
  refine ⟨min windowBound orderBound, lt_min hwindowBound horderBound, ?_⟩
  intro u hu first second hne hmem
  have huWindow : u ∈ Set.Icc 0 windowBound := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huOrder : u ∈ Set.Icc 0 orderBound := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  have holdMem : toyAffineCrossingTime X V first second ∈ Set.Icc 0 (2 * tau) :=
    (hwindow u huWindow first second hne).1.mp hmem
  obtain ⟨index, ⟨hparity, hpair⟩, _⟩ :=
    (toyPolygonPair_window_iff_existsUnique m hm tau htau first second hne).mp holdMem
  have hnative := toyPolygonPair_crossingTime_eq_group m hm tau htau index.1 index.2 hparity
  change toyAffineCrossingTime X V (toyPolygonPairFirst m index.1 index.2)
    (toyPolygonPairSecond m index.1 index.2) = groupTime index.1 at hnative
  have htime : toyAffineCrossingTime X V first second = groupTime index.1 := by
    rcases hpair with hordered | hswapped
    · simpa only [hordered.1, hordered.2] using hnative
    · rw [hswapped.1, hswapped.2] at hnative
      calc
        toyAffineCrossingTime X V first second = toyAffineCrossingTime X V second first := by
          unfold toyAffineCrossingTime
          rw [← neg_sub (X first) (X second), ← neg_sub (V second) (V first), neg_div_neg_eq]
        _ = groupTime index.1 := hnative
  have hgroup : groupTime 0 ≤ groupTime index.1 :=
    (toy_polygon_group_times_strictMono m hm tau htau).monotone (by exact Fin.zero_le _)
  apply (horder u huOrder).2.1 first second
  rw [htime]
  exact hbeforeFirst.trans_le hgroup

end Boltzmann.Molecule
