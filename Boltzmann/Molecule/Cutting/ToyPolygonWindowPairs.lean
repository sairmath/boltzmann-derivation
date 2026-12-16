module

public import Boltzmann.Molecule.Cutting.ToyPolygonWindow
public import Boltzmann.Molecule.Cutting.ToyPolygonPairCoverage

/-!
# Every original pair in the window has one original native index

The existing exact time-window classification and pointwise original-pair
coverage are combined without constructing any correspondence from counts.
The index is the original `(group, atom)`, and both possible orientations
of the original distinct label pair remain in the conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private theorem toy_group_residue_value (m : ℕ) (hm : 2 ≤ m) (group : Fin 4) :
    (group.val + (2 * m + 2) - 1) % (2 * m + 2) =
      if group.val = 0 then 2 * m + 1 else group.val - 1 := by
  have hg := group.isLt
  by_cases hzero : group.val = 0
  · rw [ite_eq_left hzero, hzero]
    simp only [Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right hzero,
      show group.val + (2 * m + 2) - 1 = (group.val - 1) + (2 * m + 2) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem toy_group_residue_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (fun group : Fin 4 =>
      (group.val + (2 * m + 2) - 1) % (2 * m + 2)) := by
  intro first second h
  dsimp only at h
  rw [toy_group_residue_value m hm first, toy_group_residue_value m hm second] at h
  have hf := first.isLt
  have hs := second.isLt
  apply Fin.ext
  split_ifs at h <;> omega

private theorem toy_residue_cases_iff_group (m : ℕ) (hm : 2 ≤ m) (residue : ℕ) :
    (residue = 2 * m + 1 ∨ residue = 0 ∨ residue = 1 ∨ residue = 2) ↔
      ∃ group : Fin 4,
        residue = (group.val + (2 * m + 2) - 1) % (2 * m + 2) := by
  constructor
  · rintro (h | h | h | h)
    · refine ⟨0, ?_⟩
      rw [toy_group_residue_value m hm]
      simpa using h
    · refine ⟨1, ?_⟩
      rw [toy_group_residue_value m hm]
      simpa using h
    · refine ⟨2, ?_⟩
      rw [toy_group_residue_value m hm]
      simpa using h
    · refine ⟨3, ?_⟩
      rw [toy_group_residue_value m hm]
      simpa using h
  · rintro ⟨group, h⟩
    rw [toy_group_residue_value m hm] at h
    have hg := group.isLt
    split_ifs at h <;> omega

private theorem toy_residue_cases_iff_unique_pair (m : ℕ) (hm : 2 ≤ m)
    (first second : Fin (2 * m + 2)) (hne : first ≠ second) :
    ((first.val + second.val) % (2 * m + 2) = 2 * m + 1 ∨
      (first.val + second.val) % (2 * m + 2) = 0 ∨
      (first.val + second.val) % (2 * m + 2) = 1 ∨
      (first.val + second.val) % (2 * m + 2) = 2) ↔
    ∃! index : Fin 4 × Fin (2 * m + 1),
      index.2.val % 2 = index.1.val % 2 ∧
        ((toyPolygonPairFirst m index.1 index.2 = first ∧
          toyPolygonPairSecond m index.1 index.2 = second) ∨
         (toyPolygonPairFirst m index.1 index.2 = second ∧
          toyPolygonPairSecond m index.1 index.2 = first)) := by
  rw [toy_residue_cases_iff_group m hm]
  constructor
  · rintro ⟨group, hgroup⟩
    obtain ⟨atom, hatom, hunique⟩ :=
      (toyPolygonPair_group_iff_existsUnique m hm group first second hne).mp hgroup
    refine ⟨(group, atom), hatom, ?_⟩
    rintro ⟨otherGroup, otherAtom⟩ hother
    have hotherGroup : (first.val + second.val) % (2 * m + 2) =
        (otherGroup.val + (2 * m + 2) - 1) % (2 * m + 2) := by
      have hsum := toyPolygonPair_sum_mod m otherGroup otherAtom
      rcases hother.2 with hordered | hswapped
      · simpa only [hordered.1, hordered.2] using hsum
      · simpa only [hswapped.1, hswapped.2, Nat.add_comm] using hsum
    have hgroups : otherGroup = group :=
      toy_group_residue_injective m hm (hotherGroup.symm.trans hgroup)
    subst otherGroup
    exact Prod.ext rfl (hunique otherAtom hother)
  · rintro ⟨⟨group, atom⟩, hatom, _⟩
    refine ⟨group, ?_⟩
    have hsum := toyPolygonPair_sum_mod m group atom
    rcases hatom.2 with hordered | hswapped
    · simpa only [hordered.1, hordered.2] using hsum
    · simpa only [hswapped.1, hswapped.2, Nat.add_comm] using hsum

/-- The actual crossing time of any specified distinct original label
pair belongs to the closed two-layer window exactly when that unordered
pair is the original pair of one unique native `(group, atom)` index. -/
theorem toyPolygonPair_window_iff_existsUnique (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (first second : Fin (2 * m + 2))
    (hne : first ≠ second) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    toyAffineCrossingTime X V first second ∈ Set.Icc 0 (2 * tau) ↔
      ∃! index : Fin 4 × Fin (2 * m + 1),
        index.2.val % 2 = index.1.val % 2 ∧
          ((toyPolygonPairFirst m index.1 index.2 = first ∧
            toyPolygonPairSecond m index.1 index.2 = second) ∨
           (toyPolygonPairFirst m index.1 index.2 = second ∧
            toyPolygonPairSecond m index.1 index.2 = first)) := by
  exact (toy_polygon_crossingTime_mem_Icc_iff m hm tau htau first second hne).trans
    (toy_residue_cases_iff_unique_pair m hm first second hne)

/-- The same unique original native index characterizes the open window;
in particular this pair classification includes no boundary event. -/
theorem toyPolygonPair_open_window_iff_existsUnique (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (first second : Fin (2 * m + 2))
    (hne : first ≠ second) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    toyAffineCrossingTime X V first second ∈ Set.Ioo 0 (2 * tau) ↔
      ∃! index : Fin 4 × Fin (2 * m + 1),
        index.2.val % 2 = index.1.val % 2 ∧
          ((toyPolygonPairFirst m index.1 index.2 = first ∧
            toyPolygonPairSecond m index.1 index.2 = second) ∨
           (toyPolygonPairFirst m index.1 index.2 = second ∧
            toyPolygonPairSecond m index.1 index.2 = first)) := by
  exact (toy_polygon_crossingTime_mem_Ioo_iff m hm tau htau first second hne).trans
    (toy_residue_cases_iff_unique_pair m hm first second hne)

end Boltzmann.Molecule
