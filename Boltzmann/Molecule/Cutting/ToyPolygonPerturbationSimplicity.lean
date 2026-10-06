module

public import Boltzmann.Molecule.Cutting.ToyPolygonGroupVelocity
public import Boltzmann.Molecule.Cutting.ToyAffinePerturbationOrder

/-!
# Distinct perturbed times of all actual native polygon pairs

One positive perturbation bound separates every two distinct native
group/atom indices. Across groups, the original strict time order persists
by finite continuity. Within a group, the exact quadratic shift and signed
velocity sums separate distinct original atoms for every positive parameter.
The bound is chosen before all original native indices and has no epsilon
dependence. Window membership and coverage of all original label pairs are
separate statements; no physical simplicity or trajectory is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- For every sufficiently small positive quadratic perturbation, all
different actual same-parity group/atom indices have different pair times.
The pairs retain their original two labels and their original orientations. -/
theorem toyPolygonPair_quadratic_native_times_distinct (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (firstGroup secondGroup : Fin 4) (firstAtom secondAtom : Fin (2 * m + 1)),
        firstAtom.val % 2 = firstGroup.val % 2 →
        secondAtom.val % 2 = secondGroup.val % 2 →
        (firstGroup, firstAtom) ≠ (secondGroup, secondAtom) →
        toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
            (toyPolygonPairFirst m firstGroup firstAtom)
            (toyPolygonPairSecond m firstGroup firstAtom) ≠
          toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
            (toyPolygonPairFirst m secondGroup secondAtom)
            (toyPolygonPairSecond m secondGroup secondAtom) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  obtain ⟨eta, heta, hstable⟩ := toyAffineCrossingTime_quadratic_order_stability X V 0 (2 * tau)
  refine ⟨eta, heta, ?_⟩
  intro u hu firstGroup secondGroup firstAtom secondAtom hfirst hsecond hne
  have groupOrder (g h : Fin 4) (a b : Fin (2 * m + 1))
      (ha : a.val % 2 = g.val % 2) (hb : b.val % 2 = h.val % 2) (hgh : g < h) :
      toyAffineCrossingTime X V (toyPolygonPairFirst m g a) (toyPolygonPairSecond m g a) <
        toyAffineCrossingTime X V (toyPolygonPairFirst m h b) (toyPolygonPairSecond m h b) := by
    have hfirstTime := toyPolygonPair_crossingTime_eq_group m hm tau htau g a ha
    have hsecondTime := toyPolygonPair_crossingTime_eq_group m hm tau htau h b hb
    change toyAffineCrossingTime X V _ _ = _ at hfirstTime hsecondTime
    rw [hfirstTime, hsecondTime]
    exact toy_polygon_group_times_strictMono m hm tau htau hgh
  by_cases hg : firstGroup = secondGroup
  · subst secondGroup
    have hatoms : firstAtom ≠ secondAtom := by
      intro h
      exact hne (by rw [h])
    exact toyPolygonPair_quadratic_crossing_ne m hm tau htau u hu.1 firstGroup
      firstAtom secondAtom hfirst hsecond hatoms
  · have hpreserve := (hstable u ⟨hu.1.le, hu.2⟩).1
    rcases lt_or_gt_of_ne hg with hlt | hgt
    · exact (hpreserve _ _ _ _
        (groupOrder firstGroup secondGroup firstAtom secondAtom hfirst hsecond hlt)).ne
    · exact (hpreserve _ _ _ _
        (groupOrder secondGroup firstGroup secondAtom firstAtom hsecond hfirst hgt)).ne'

end Boltzmann.Molecule
