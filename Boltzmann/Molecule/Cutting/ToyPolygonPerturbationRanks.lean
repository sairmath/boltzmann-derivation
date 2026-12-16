module

public import Boltzmann.Molecule.Cutting.ToyPolygonPairIsolated
public import Boltzmann.Molecule.Cutting.ToyPolygonSortedRanks
public import Boltzmann.Molecule.Cutting.ToySortedPerturbationRanks

/-!
# Uniform preservation of the original polygon pair ranks

A single positive perturbation interval preserves both original physical
ranks of every native polygon atom. The size is chosen after the original
polygon and time scale, independently of any later sphere diameter. The
conclusion uses the existing canonical sorter at each pair's own actual
perturbed crossing time, with no rank-preservation assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Filter Topology

/-- All original native pair ranks persist simultaneously in a neighborhood
of zero quadratic perturbation, evaluated at each pair's own crossing time. -/
theorem toyGhostLabelPermutation_polygon_pairs_eventually (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ (group : Fin 4) (atom : Fin (2 * m + 1)),
      atom.val % 2 = group.val % 2 →
      let Y := fun label => X label + u * V label ^ 2
      let pairTime := toyAffineCrossingTime Y V
        (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom)
      toyGhostLabelPermutation Y V pairTime atom.castSucc = toyPolygonPairFirst m group atom ∧
        toyGhostLabelPermutation Y V pairTime atom.succ = toyPolygonPairSecond m group atom := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  change ∀ᶠ u in 𝓝 (0 : ℝ), ∀ (group : Fin 4) (atom : Fin (2 * m + 1)),
    atom.val % 2 = group.val % 2 → _
  apply Filter.eventually_all.mpr
  intro group
  apply Filter.eventually_all.mpr
  intro atom
  by_cases hparity : atom.val % 2 = group.val % 2
  · let first := toyPolygonPairFirst m group atom
    let second := toyPolygonPairSecond m group atom
    have hvelocity : V first ≠ V second := by
      have hpos := (toyPolygonPair_velocity_difference m hm group atom hparity tau htau).2
      change 0 < V first - V second at hpos
      exact ne_of_gt (sub_pos.mp hpos)
    have hthird : ∀ other, other ≠ first → other ≠ second →
        X other + toyAffineCrossingTime X V first second * V other ≠
          X first + toyAffineCrossingTime X V first second * V first :=
      toyPolygonPair_no_third_at_crossing m hm tau htau group atom hparity
    have htime := toyPolygonPair_crossingTime_eq_group m hm tau htau group atom hparity
    have hranks :
        (toyGhostLabelPermutation X V (toyAffineCrossingTime X V first second)).symm first = atom.castSucc ∧
        (toyGhostLabelPermutation X V (toyAffineCrossingTime X V first second)).symm second = atom.succ := by
      change toyAffineCrossingTime X V first second = _ at htime
      rw [htime, toyGhostLabelPermutation_polygon_group m hm tau htau group]
      exact toyPolygonRankEnumeration_symm_pair m group atom hparity
    filter_upwards [toyGhostLabelPermutation_eventually_rank_eq_at_crossing X V first second
      hvelocity hthird] with u hu _
    change toyGhostLabelPermutation _ V _ atom.castSucc = first ∧
      toyGhostLabelPermutation _ V _ atom.succ = second
    rw [← hranks.1, ← hranks.2, hu.1, hu.2]
    constructor <;> exact Equiv.apply_symm_apply _ _
  · exact Eventually.of_forall fun _ h => (hparity h).elim

/-- One positive closed perturbation interval preserves every original
native pair at its original two adjacent physical ranks. -/
theorem toyGhostLabelPermutation_polygon_pairs_small (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta,
      ∀ (group : Fin 4) (atom : Fin (2 * m + 1)), atom.val % 2 = group.val % 2 →
      let Y := fun label => X label + u * V label ^ 2
      let pairTime := toyAffineCrossingTime Y V
        (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom)
      toyGhostLabelPermutation Y V pairTime atom.castSucc = toyPolygonPairFirst m group atom ∧
        toyGhostLabelPermutation Y V pairTime atom.succ = toyPolygonPairSecond m group atom := by
  dsimp only
  obtain ⟨delta, hdelta, hball⟩ := Metric.eventually_nhds_iff.mp
    (toyGhostLabelPermutation_polygon_pairs_eventually m hm tau htau)
  refine ⟨delta / 2, half_pos hdelta, ?_⟩
  intro u hu
  apply hball
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
  exact lt_of_le_of_lt hu.2 (half_lt_self hdelta)

end Boltzmann.Molecule
