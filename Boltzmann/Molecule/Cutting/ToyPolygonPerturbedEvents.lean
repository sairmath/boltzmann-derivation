module

public import Boltzmann.Molecule.Cutting.ToyPolygonPerturbationSimplicity
public import Boltzmann.Molecule.Cutting.ToyPolygonPerturbationWindow
public import Boltzmann.Molecule.Cutting.ToyPolygonWindowPairs

/-!
# Actual original-pair event simplicity in the perturbed polygon window

One positive perturbation bound simultaneously preserves the original
window and separates all different native group/atom events. Every actual
original pair whose perturbed time lies in the window is therefore covered
by an actual native pair. Equal perturbed times force the same native index
and hence the same unordered original labels. The argument uses literal
pair identities, not a count of events or a supplied simplicity premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private theorem toy_crossing_time_of_pair_identity {N : ℕ} (X V : Fin N → ℝ)
    (first second left right : Fin N)
    (hpair : (left = first ∧ right = second) ∨ (left = second ∧ right = first)) :
    toyAffineCrossingTime X V left right = toyAffineCrossingTime X V first second := by
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · unfold toyAffineCrossingTime
    rw [← neg_sub (X right) (X left), ← neg_sub (V left) (V right), neg_div_neg_eq]

/-- Equal actual perturbed times in the closed two-layer window come
from the same unordered original label pair, uniformly for every sufficiently
small positive perturbation. No coverage or simplicity hypothesis is added. -/
theorem toy_polygon_quadratic_pair_events_simple (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let time := fun (u : ℝ) (first second : Fin (2 * m + 2)) =>
      toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ first second third fourth : Fin (2 * m + 2), first ≠ second → third ≠ fourth →
        time u first second ∈ Set.Icc 0 (2 * tau) →
        time u first second = time u third fourth →
        (third = first ∧ fourth = second) ∨ (third = second ∧ fourth = first) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let time := fun (u : ℝ) (first second : Fin (2 * m + 2)) =>
    toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V first second
  obtain ⟨windowBound, hwindowBound, hwindow⟩ := toy_polygon_quadratic_window_stability m hm tau htau
  obtain ⟨nativeBound, hnativeBound, hnative⟩ :=
    toyPolygonPair_quadratic_native_times_distinct m hm tau htau
  refine ⟨min windowBound nativeBound, lt_min hwindowBound hnativeBound, ?_⟩
  intro u hu first second third fourth hfirstNe hsecondNe hmem hequal
  change time u first second ∈ Set.Icc 0 (2 * tau) at hmem
  change time u first second = time u third fourth at hequal
  have huWindow : u ∈ Set.Icc 0 windowBound := ⟨hu.1.le, hu.2.trans (min_le_left _ _)⟩
  have huNative : u ∈ Set.Ioc 0 nativeBound := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  have hfirstOld : toyAffineCrossingTime X V first second ∈ Set.Icc 0 (2 * tau) :=
    (hwindow u huWindow first second hfirstNe).1.mp hmem
  have hsecondMem : time u third fourth ∈ Set.Icc 0 (2 * tau) := by
    rw [← hequal]
    exact hmem
  have hsecondOld : toyAffineCrossingTime X V third fourth ∈ Set.Icc 0 (2 * tau) :=
    (hwindow u huWindow third fourth hsecondNe).1.mp hsecondMem
  obtain ⟨firstIndex, ⟨hfirstParity, hfirstPair⟩, _⟩ :=
    (toyPolygonPair_window_iff_existsUnique m hm tau htau first second hfirstNe).mp hfirstOld
  obtain ⟨secondIndex, ⟨hsecondParity, hsecondPair⟩, _⟩ :=
    (toyPolygonPair_window_iff_existsUnique m hm tau htau third fourth hsecondNe).mp hsecondOld
  have hfirstTime := toy_crossing_time_of_pair_identity (fun label => X label + u * V label ^ 2) V
    first second _ _ hfirstPair
  have hsecondTime := toy_crossing_time_of_pair_identity (fun label => X label + u * V label ^ 2) V
    third fourth _ _ hsecondPair
  have hindices : firstIndex = secondIndex := by
    by_contra hne
    apply hnative u huNative firstIndex.1 secondIndex.1 firstIndex.2 secondIndex.2
      hfirstParity hsecondParity hne
    exact hfirstTime.trans (hequal.trans hsecondTime.symm)
  rw [← hindices] at hsecondPair
  rcases hfirstPair with ⟨hfirstLeft, hfirstRight⟩ | ⟨hfirstLeft, hfirstRight⟩
  · rcases hsecondPair with ⟨hsecondLeft, hsecondRight⟩ | ⟨hsecondLeft, hsecondRight⟩
    · exact Or.inl ⟨hsecondLeft.symm.trans hfirstLeft, hsecondRight.symm.trans hfirstRight⟩
    · exact Or.inr ⟨hsecondRight.symm.trans hfirstRight, hsecondLeft.symm.trans hfirstLeft⟩
  · rcases hsecondPair with ⟨hsecondLeft, hsecondRight⟩ | ⟨hsecondLeft, hsecondRight⟩
    · exact Or.inr ⟨hsecondLeft.symm.trans hfirstLeft, hsecondRight.symm.trans hfirstRight⟩
    · exact Or.inl ⟨hsecondRight.symm.trans hfirstRight, hsecondLeft.symm.trans hfirstLeft⟩

end Boltzmann.Molecule
