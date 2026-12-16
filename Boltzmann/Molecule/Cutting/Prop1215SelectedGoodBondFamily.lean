module

public import Boltzmann.Molecule.Cutting.Prop1215SelectedYBondCounted
public import Boltzmann.Molecule.Cutting.Prop1215SelectedOriginalBondCount

/-!
# One actual original S3 family with counted lower endpoints

Combine the direct-upper and actual-Y arguments before choosing bonds.
The resulting single injective family has original lower components that
satisfy the two-boundary test. Its choice is independent of the earlier
arbitrary candidate family and is passed explicitly to later consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

/-- Every original S3 line has an attached original bond whose lower
component passes the original two-boundary test. -/
theorem q1215_actual_S3_good_original_bond
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212Upper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (forestLower : M.IsForestIn hbond (R.atomsAtThin lower))
    (p : M.Line) (selected : p ∈ c1215S3 sel lower) :
    let Y := proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
    ∃ e : M.BondEdge, hbond.parentAtom e ∈ R.atomsAtThin sel.zetaU ∪ Y ∧
      hbond.childAtom e ∈ R.atomsAtThin lower ∧ tc15AttachedTo M hbond Y e p ∧
      ∃ c : M.BondComponent (R.atomsAtThin lower), hbond.childAtom e ∈ M.componentOfClass (R.atomsAtThin lower) c ∧
        2 ≤ (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
          (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU)).card := by
  intro Y
  by_cases meetsMiddle : M.LineIntersectsAtomSet (R.atomsThinIoo lower sel.zetaU) p
  · obtain ⟨a, aMiddle, aLine⟩ := meetsMiddle
    have info := (R.mem_atomsThinIoo lower sel.zetaU a).mp aMiddle
    have aBand : a ∈ R.atomsThinIcc lower sel.zetaZero :=
      (R.mem_atomsThinIcc lower sel.zetaZero a).mpr ⟨info.1, ThinLayer.le_of_lt info.2.1,
        layerSelection_le_zetaZero_of_lt sel.layerBelow_succ (Nat.lt_succ_of_le (cap a)) info.2.2⟩
    have aY := q1213_actual_Y_captures_S3 sel cap lower p selected a aMiddle aLine
    obtain ⟨c, e, parent, child, attached, counted⟩ := q1215_actual_S3_Y_crossing_counted
      path empty ordered sel lower forestLower p selected ⟨a, aBand⟩ aY aLine
    exact ⟨e, Finset.mem_union_right _ parent, M.componentOfClass_subset _ c child,
      attached, c, child, counted⟩
  · have selectedS2 := c1215S3_subset_S2 sel lower selected
    have pSelected := c1215S2_subset_lineSet sel lower selectedS2
    have meetsUpper : M.LineIntersectsAtomSet (R.atomsAtThin sel.zetaU) p := (Finset.mem_filter.mp pSelected).2
    have meetsBand : M.LineIntersectsAtomSet (R.atomsThinIcc lower sel.zetaZero) p := by
      have candidate := ((c1215mem_connectedSet sel lower p).mp ((c1215mem_S2 sel lower p).mp selectedS2).1).2
      rcases candidate with ⟨a, aLine, _⟩ | ⟨_, _, _, a, _, aB, _, aLine, _, _⟩
      · exact ⟨a.val, a.property, aLine⟩
      · exact ⟨a, aB, aLine⟩
    obtain ⟨a, aBand, aLine⟩ := meetsBand
    have info := (R.mem_atomsThinIcc lower sel.zetaZero a).mp aBand
    have loHi := ThinLayer.lt_of_le_of_lt (ThinLayer.le_trans info.2.1 info.2.2) sel.zetaZero_lt
    have aLower : a ∈ R.atomsAtThin lower := by
      by_contra absent
      exact meetsMiddle ⟨a, tc15_sdiff_subset_atomsThinIoo R sel.zetaZero_lt
        (Finset.mem_sdiff.mpr ⟨aBand, absent⟩), aLine⟩
    obtain ⟨e, owner, childLower, parentUpper⟩ := q1215_actual_line_crosses_from_lower_to_upper R path hbond
      empty ordered lower sel.zetaU loHi p ⟨a, aLower, aLine⟩ meetsUpper meetsMiddle
    let c := M.atomBondComponent (R.atomsAtThin lower) ⟨hbond.childAtom e, childLower⟩
    have child : hbond.childAtom e ∈ M.componentOfClass (R.atomsAtThin lower) c :=
      (M.mem_componentOfClass _ c _).mpr ⟨childLower, rfl⟩
    exact ⟨e, Finset.mem_union_left _ parentUpper, childLower, Or.inl owner, c, child,
      q1215_actual_S3_upper_crossing_counted path empty ordered sel lower forestLower p selected c e
        owner parentUpper child⟩

/-- Choose the good original bonds once. Unique crossing-line incidence
of actual Y makes this same good family injective. -/
theorem q1215_actual_S3_good_bond_embedding
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212Upper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (forestLower : M.IsForestIn hbond (R.atomsAtThin lower)) :
    let Y := proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
    ∃ bonds : {p : M.Line // p ∈ c1215S3 sel lower} ↪ M.BondEdge,
      ∀ p, hbond.parentAtom (bonds p) ∈ R.atomsAtThin sel.zetaU ∪ Y ∧
        hbond.childAtom (bonds p) ∈ R.atomsAtThin lower ∧ tc15AttachedTo M hbond Y (bonds p) p.val ∧
        ∃ c : M.BondComponent (R.atomsAtThin lower),
          hbond.childAtom (bonds p) ∈ M.componentOfClass (R.atomsAtThin lower) c ∧
          2 ≤ (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
            (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU)).card := by
  intro Y
  let S := c1215S3 sel lower
  have existsBond (p : {p : M.Line // p ∈ S}) :=
    q1215_actual_S3_good_original_bond path empty ordered cap sel lower forestLower p.val p.property
  let choose : {p : M.Line // p ∈ S} → M.BondEdge := fun p => (existsBond p).choose
  have spec (p : {p : M.Line // p ∈ S}) := (existsBond p).choose_spec
  have lineSubset : S ⊆ data.linesCrossingAt sel.layerBelow := fun _ member =>
    definition1212LineSet_subset data R sel.layerBelow sel.layerOne sel.thinIndex
      (c1215S2_subset_lineSet sel lower (c1215S3_subset_S2 sel lower member))
  have unique := q1213_actual_Y_meets_unique_line R hbond (data.linesCrossingAt sel.layerBelow)
    sel.lineSet S lineSubset (some lower) sel.zetaU
  have injective : Function.Injective choose := by
    intro p q same
    have pAttach : tc15AttachedTo M hbond Y (choose p) p.val := (spec p).2.2.1
    have qAttach : tc15AttachedTo M hbond Y (choose p) q.val := same ▸ (spec q).2.2.1
    exact Subtype.ext (tc15_line_eq_of_attachedTo unique p.property q.property pAttach qAttach)
  exact ⟨⟨choose, injective⟩, spec⟩

end Boltzmann.Molecule.RawIncidence
