module

public import Boltzmann.Estimates.Prop1215OriginalVComponents

/-!
# The exact original G counts Option 2 free components

Use the literal V-to-lower-component embedding and its exact attached
range. Every V component has a boundary bond to the retained target, so
not having exactly one boundary bond means having at least two. This is
the printed original G, with its original component and bond identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The number of V components with boundary cardinality different from
one is exactly the original G, provided the attachment target is retained. -/
theorem q1215_original_V_free_components_card
    (hbond : M.BondOrientationWellFormed) (D W W' : Finset M.Atom) (targetInside : W ⊆ W') :
    let V := M.definition1214V hbond D W
    (Finset.univ.filter (fun c : M.BondComponent V =>
      (M.udBondsBetween hbond (M.componentOfClass V c) W').card ≠ 1)).card =
      M.definition1214G hbond D W W' := by
  classical
  intro V
  obtain ⟨components, members, range⟩ := q1215_original_V_component_correspondence hbond D W
  have same (c : M.BondComponent V) : M.componentOfClass V c = M.componentOfClass D (components c) := by
    ext a
    exact members c a
  unfold definition1214G
  apply Finset.card_bij (fun c _ => components c)
  · intro c member
    have notOne := (Finset.mem_filter.mp member).2
    rw [same] at notOne
    have attached := (range (components c)).mp ⟨c, rfl⟩
    have positive : 0 < (M.udBondsBetween hbond (M.componentOfClass D (components c)) W').card :=
      Finset.card_pos.mpr (attached.mono (M.ud_udBondsBetween_subset hbond (Finset.Subset.refl _) targetInside))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, attached, by omega⟩
  · intro c _ d _ equal
    exact components.injective equal
  · intro d member
    obtain ⟨attached, two⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨c, equal⟩ := (range d).mpr attached
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, equal⟩
    rw [same, equal]
    omega

/-- The printed fixed/free choice on the unchanged original V has exactly
the original Definition 12.14 G free components. -/
theorem q1215_option2_original_free_count_eq_G
    (hbond : M.BondOrientationWellFormed) {layers : LayerData M}
    (R : layers.Refinement) (lower upper : ThinLayer layers.bounds) (Y : Finset M.Atom)
    (yMiddle : Y ⊆ R.atomsThinIoo lower upper) :
    (Finset.univ.filter (fun c : M.BondComponent (M.definition1214LayerV hbond R lower upper Y) =>
      ¬ M.definition1214Option2CutAsFixed hbond R lower upper Y c)).card =
      M.definition1214LayerG hbond R lower upper Y := by
  have targetInside : R.atomsAtThin upper ∪ Y ⊆ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper :=
    Finset.union_subset_union (Finset.Subset.refl _) yMiddle
  calc
    _ = (Finset.univ.filter (fun c : M.BondComponent (M.definition1214LayerV hbond R lower upper Y) =>
        (M.udBondsBetween hbond (M.componentOfClass (M.definition1214LayerV hbond R lower upper Y) c)
          (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)).card ≠ 1)).card := by
      apply congrArg Finset.card
      ext c
      simp only [Finset.mem_filter, definition1214Option2CutAsFixed, ne_eq]
    _ = _ := q1215_original_V_free_components_card hbond (R.atomsAtThin lower)
      (R.atomsAtThin upper ∪ Y) (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) targetInside

end Boltzmann.HardSphere
