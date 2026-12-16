module

public import Boltzmann.Estimates.Prop1215ActualComponentMiddleEntry
public import Boltzmann.Estimates.Prop1215ActualEndpointCutGuards
public import Boltzmann.Molecule.Cutting.Prop1213YUniqueAttachment
public import Boltzmann.Molecule.Cutting.Prop1213YForest

/-!
# The absent-lower branch has its own forest entry

The literal none-selection Y and upper fiber form a forest by the original
unique upper attachment. On the actual free band bounded above by zetaU,
cutting the unselected strict-lower components leaves exactly upper union Y.
Thin order proves its no-C-top-fixed-end condition, while component closure
keeps every Y port nonfixed. No empty lowest-thin-fiber premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The original none-selection itself supplies the forest of upper
union Y; its unique attachment is proved from the actual upper selector. -/
theorem q1217_none_original_upper_forest
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {layers : LayerData M} (R : layers.Refinement) (hbond : M.BondOrientationWellFormed)
    (span : layers.AtomsWithinLifespans)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212Upper layers hbond R gamma K)
    (forestUpper : M.IsForestIn hbond (R.atomsAtThin sel.zetaU)) :
    M.IsForestIn hbond
      (proposition1213Y R hbond (layers.linesCrossingAt sel.layerBelow) sel.lineSet none sel.zetaU ∪
        R.atomsAtThin sel.zetaU) := by
  let Y := proposition1213Y R hbond (layers.linesCrossingAt sel.layerBelow) sel.lineSet none sel.zetaU
  have inside : Y ⊆ R.atomsThinIio sel.zetaU :=
    proposition1213Y_subset R hbond (layers.linesCrossingAt sel.layerBelow) sel.lineSet none sel.zetaU
  have apart : Disjoint Y (R.atomsAtThin sel.zetaU) := by
    apply Finset.disjoint_left.mpr
    intro a inY inUpper
    have strict := ((R.mem_atomsThinIio sel.zetaU a).mp (inside inY)).2
    have layer := ((R.mem_atomsAtThin sel.zetaU a).mp inUpper).2
    exact ThinLayer.lt_irrefl _ (layer ▸ strict)
  exact M.forestUnion_isForestIn hbond apart
    (q1213_actual_Y_isForest R hbond (layers.linesCrossingAt sel.layerBelow) sel.lineSet none sel.zetaU)
    forestUpper (q1213_actual_Y_unique_upper_attachment path span ordered sel none)

/-- On the genuine free band with no atoms above upper, the none middle
cut derives the entire forest/no-top entry and keeps all Y atoms at degree
four. The source union forest and component closure are geometric facts. -/
theorem q1217_none_component_forest_entry
    {M : RawIncidence} (path : M.LinePathWellFormed) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (upper : ThinLayer layers.bounds) (allBelow : ∀ a, (R.thinLayer a).Le upper)
    (Y : Finset M.Atom) (inside : Y ⊆ R.atomsThinIio upper)
    (closed : ∀ a ∈ Y, ∀ b ∈ R.atomsThinIio upper, M.BondAdjacent a b → b ∈ Y)
    (hbond : M.BondOrientationWellFormed)
    (forest : M.IsForestIn hbond (Y ∪ R.atomsAtThin upper)) :
    let S := Finset.univ \ (R.atomsThinIio upper \ Y)
    S = Y ∪ R.atomsAtThin upper ∧ M.IsForestIn hbond S ∧
      M.NoCTopFixedEndIn S S ∧ Y ⊆ S ∧ M.yfeNoFixedEndIn S (S ∩ Y) ∧
      ∀ a ∈ Y, M.degreeIn S a = 4 := by
  intro S
  obtain ⟨keep, free⟩ := q1215_middle_components_cut_entry path full R empty ordered
    none upper Y inside closed
  have carrier : S = Y ∪ R.atomsAtThin upper := by
    ext a
    constructor
    · intro member
      by_cases chosen : a ∈ Y
      · exact Finset.mem_union_left _ chosen
      · apply Finset.mem_union_right
        have notBelow : ¬ (R.thinLayer a).Lt upper := by
          intro below
          exact (Finset.mem_sdiff.mp member).2
            (Finset.mem_sdiff.mpr ⟨(R.mem_atomsThinIio upper a).mpr ⟨by simp [empty], below⟩, chosen⟩)
        exact (R.mem_atomsAtThin upper a).mpr ⟨by simp [empty],
          ThinLayer.le_antisymm (allBelow a) ((ThinLayer.not_lt_iff_le _ _).mp notBelow)⟩
    · intro member
      rcases Finset.mem_union.mp member with inY | inUpper
      · exact keep inY
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro removed
        have strict := ((R.mem_atomsThinIio upper a).mp (Finset.mem_sdiff.mp removed).1).2
        have layer := ((R.mem_atomsAtThin upper a).mp inUpper).2
        exact ThinLayer.lt_irrefl _ (layer ▸ strict)
  have noTop := q1215_cut_below_preserves_upper_noTop path R ordered upper Finset.univ
    (R.atomsThinIio upper \ Y) (Finset.subset_univ _) Finset.sdiff_subset
    (by
      intro p _ _ _
      rw [M.portForm_univ]
      exact (M.isFull_iff_no_fixedEnd.mp full) _)
  refine ⟨carrier, carrier.symm ▸ forest, ?_, keep, free, ?_⟩
  · intro p member kind side fixed
    rw [carrier] at member
    rcases Finset.mem_union.mp member with inY | inUpper
    · exact free p (Finset.mem_inter.mpr ⟨keep inY, inY⟩) fixed
    · exact noTop p inUpper kind side fixed
  · intro a selected
    exact M.yfe_degreeIn_four top bottom free (Finset.mem_inter.mpr ⟨keep selected, selected⟩)

end Boltzmann.HardSphere
