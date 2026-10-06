module

public import Boltzmann.Molecule.Cutting.Prop1215SelectedOriginalBond

/-!
# Distinct original S3 lines give distinct original candidate bonds

Choose the original bond already constructed for each selected line.
Actual Y unique-line incidence proves this choice injective. Its finite
image has exactly the original S3 cardinality and therefore the original
printed 0.8 rhoThird lower count. The count concerns source candidates;
post-cleanup UD membership is not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The original S3 candidate bonds can be chosen injectively, preserving
the original endpoints and the printed line attachment for each one. -/
theorem q1215_actual_S3_original_bond_embedding
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212Upper data hbond R gamma K) (lower : ThinLayer data.bounds) :
    let Y := proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
    let S := c1215S3 sel lower
    ∃ bonds : {p : M.Line // p ∈ S} ↪ M.BondEdge,
      ∀ p, hbond.parentAtom (bonds p) ∈ R.atomsAtThin sel.zetaU ∪ Y ∧
        hbond.childAtom (bonds p) ∈ R.atomsAtThin lower ∧ tc15AttachedTo M hbond Y (bonds p) p.val := by
  intro Y S
  have existsBond (p : {p : M.Line // p ∈ S}) :=
    q1215_actual_S3_original_attached_bond path empty ordered cap sel lower p.val p.property
  let choose : {p : M.Line // p ∈ S} → M.BondEdge := fun p => (existsBond p).choose
  have spec (p : {p : M.Line // p ∈ S}) := (existsBond p).choose_spec
  have lineSubset : S ⊆ data.linesCrossingAt sel.layerBelow := fun _ member =>
    definition1212LineSet_subset data R sel.layerBelow sel.layerOne sel.thinIndex
      (c1215S2_subset_lineSet sel lower (c1215S3_subset_S2 sel lower member))
  have unique := q1213_actual_Y_meets_unique_line R hbond (data.linesCrossingAt sel.layerBelow)
    sel.lineSet S lineSubset (some lower) sel.zetaU
  have injective : Function.Injective choose := by
    intro p q same
    have pAttach : tc15AttachedTo M hbond Y (choose p) p.val := (spec p).2.2
    have qAttach : tc15AttachedTo M hbond Y (choose p) q.val := same ▸ (spec q).2.2
    exact Subtype.ext (tc15_line_eq_of_attachedTo unique p.property q.property pAttach qAttach)
  exact ⟨⟨choose, injective⟩, spec⟩

/-- A concrete finite set of original candidate bonds has exactly S3's
size and hence the original printed lower bound. This is before cleanup. -/
theorem q1215_actual_S3_original_bond_count
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212 data hbond R gamma K) (constants : C1215Constants data.bounds gamma K)
    (lower : ThinLayer data.bounds) (chosen : sel.zetaD = some lower) :
    let Y := proposition1213Y R hbond (data.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet (some lower) sel.upper.zetaU
    ∃ bonds : Finset M.BondEdge,
      bonds.card = (c1215S3 sel.upper lower).card ∧
      (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (bonds.card : ℝ) ∧
      ∀ e ∈ bonds, hbond.parentAtom e ∈ R.atomsAtThin sel.upper.zetaU ∪ Y ∧
        hbond.childAtom e ∈ R.atomsAtThin lower ∧
        ∃ p ∈ c1215S3 sel.upper lower, tc15AttachedTo M hbond Y e p := by
  intro Y
  obtain ⟨bonds, spec⟩ := q1215_actual_S3_original_bond_embedding path empty ordered cap sel.upper lower
  let image := Finset.univ.map bonds
  have card : image.card = (c1215S3 sel.upper lower).card := by simp [image]
  have count := (q1215_actual_selected_lines_source path empty ordered cap sel constants lower chosen).1
  refine ⟨image, card, ?_, ?_⟩
  · rw [card]
    exact count
  · intro e member
    obtain ⟨p, _, equal⟩ := Finset.mem_map.mp member
    subst e
    exact ⟨(spec p).1, (spec p).2.1, p.val, p.property, (spec p).2.2⟩

end Boltzmann.Molecule.RawIncidence
