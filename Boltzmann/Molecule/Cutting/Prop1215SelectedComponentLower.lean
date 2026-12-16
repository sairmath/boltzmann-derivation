module

public import Boltzmann.Molecule.Cutting.Prop1215ActualSelectedLines

/-!
# An original S3 component must meet the lower thin layer

If the selected component missed the lower layer, it would lie entirely
in the strict middle. Actual Y capture and middle-component closure put
it in Y. Its forest and unique-crossing-line properties then contradict
both defining S3 alternatives: a cycle, or connection to another crossing
line. Original line convexity identifies the component for any chosen
atom on that selected particle line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

/-- Every original closed-band component met by S3 contains a lower-layer
atom. Both the cycle and other-line alternatives are read from S3 itself. -/
theorem q1215_actual_S3_component_meets_lower
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212Upper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (p : M.Line) (selected : p ∈ c1215S3 sel lower)
    (anchor : M.AtomIn (R.atomsThinIcc lower sel.zetaZero)) (onLine : M.AtomOnLine anchor.val p) :
    ∃ d : M.AtomIn (R.atomsThinIcc lower sel.zetaZero),
      d.val ∈ R.atomsAtThin lower ∧ M.SameBondComponentWithin (R.atomsThinIcc lower sel.zetaZero) anchor d := by
  let B := R.atomsThinIcc lower sel.zetaZero
  let I := R.atomsThinIoo lower sel.zetaU
  let Y := proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
  let component := M.connectedComponentAtomsAt B anchor
  have convex : M.r105LineConvex B := by
    apply q1213_actual_thin_line_convex R path empty ordered _ (fun z => lower.Le z ∧ z.Le sel.zetaZero)
    · exact fun a => R.mem_atomsThinIcc lower sel.zetaZero a
    · intro z x u zLower uUpper zx xu
      exact ⟨ThinLayer.le_trans zLower.1 zx, ThinLayer.le_trans xu uUpper.2⟩
  have sameLine := M.r105Remark105i path convex
  by_contra absent
  have inside : component ⊆ I := by
    intro a member
    obtain ⟨aB, connected⟩ := (M.mem_connectedComponentAtomsAt B anchor a).mp member
    exact tc15_sdiff_subset_atomsThinIoo R sel.zetaZero_lt (Finset.mem_sdiff.mpr
      ⟨aB, fun aLower => absent ⟨⟨a, aB⟩, aLower, connected⟩⟩)
  have center : anchor.val ∈ component := M.anchor_mem_connectedComponentAtomsAt B anchor
  have anchorY : anchor.val ∈ Y := q1213_actual_Y_captures_S3 sel cap lower p selected
    anchor.val (inside center) onLine
  have componentClosed : ∀ a ∈ component, ∀ b ∈ B, M.BondAdjacent a b → b ∈ component := by
    intro a aComp b bB adjacent
    obtain ⟨_, joined⟩ := (M.mem_connectedComponentAtomsAt B anchor a).mp aComp
    exact (M.mem_connectedComponentAtomsAt B anchor b).mpr
      ⟨bB, Relation.EqvGen.trans _ _ _ joined (Relation.EqvGen.rel _ _ adjacent)⟩
  have yClosed := q1213_actual_Y_component_closed R hbond (data.linesCrossingAt sel.layerBelow)
    sel.lineSet (some lower) sel.zetaU
  have retain (a : M.AtomIn B) (joined : M.SameBondComponentWithin B anchor a) :
      ∃ aY : a.val ∈ Y, M.SameBondComponentWithin Y ⟨anchor.val, anchorY⟩ ⟨a.val, aY⟩ := by
    have aComp := (M.mem_connectedComponentAtomsAt B anchor a.val).mpr ⟨a.property, joined⟩
    have inComponent := M.opt1_sameBondComponent_restrict componentClosed joined center aComp
    have inMiddle := M.forestUnion_sameBondComponentWithin_mono inside inComponent
    have aY := (M.opt1_mem_of_sameBondComponent yClosed inMiddle).mp anchorY
    exact ⟨aY, M.opt1_sameBondComponent_restrict yClosed inMiddle anchorY aY⟩
  have subsetY : component ⊆ Y := by
    intro a member
    obtain ⟨aB, joined⟩ := (M.mem_connectedComponentAtomsAt B anchor a).mp member
    exact (retain ⟨a, aB⟩ joined).choose
  have forest := M.opt1_isForestIn_of_subset hbond subsetY
    (q1213_actual_Y_isForest R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU)
  rcases ((c1215mem_S3 sel lower p).mp selected).2 with cycle | partner
  · obtain ⟨a, aLine, cycle⟩ := cycle
    have joined := sameLine p anchor a onLine aLine
    have equal := M.connectedComponentAtomsAt_eq_of_same B joined
    rw [← equal] at cycle
    exact (M.isForestIn_iff_not_isCyclic hbond component).mp forest cycle
  · obtain ⟨q, qCross, _, different, a, b, aB, bB, aLine, bLine, joined⟩ := partner
    have toA := sameLine p anchor ⟨a, aB⟩ onLine aLine
    have toB := Relation.EqvGen.trans _ _ _ toA joined
    obtain ⟨bY, sameY⟩ := retain ⟨b, bB⟩ toB
    have pCross := definition1212LineSet_subset data R sel.layerBelow sel.layerOne sel.thinIndex
      (c1215S2_subset_lineSet sel lower (c1215S3_subset_S2 sel lower selected))
    have unique := q1213_actual_Y_meets_unique_line R hbond (data.linesCrossingAt sel.layerBelow)
      sel.lineSet (data.linesCrossingAt sel.layerBelow) (Finset.Subset.refl _) (some lower) sel.zetaU
    exact different (unique ⟨anchor.val, anchorY⟩ p q pCross qCross
      ⟨anchor.val, M.anchor_mem_connectedComponentAtomsAt Y _, onLine⟩
      ⟨b, (M.mem_connectedComponentAtomsAt Y _ b).mpr ⟨bY, sameY⟩, bLine⟩).symm

end Boltzmann.Molecule.RawIncidence
