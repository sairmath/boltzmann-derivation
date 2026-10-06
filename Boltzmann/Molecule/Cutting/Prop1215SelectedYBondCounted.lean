module

public import Boltzmann.Molecule.Cutting.Prop1215AttachedLowerClosure
public import Boltzmann.Molecule.Cutting.Prop1215SelectedUpperBondCounted

/-!
# An original S3 line through Y has a counted lower neighbour

If all original lower components attached to its Y component failed the
two-boundary test, attaching them would preserve a forest and close that
component inside the selected band. The S3 cycle alternative is then
impossible. The other-line alternative returns its partner line to the
same Y component, contradicting that component's unique crossing line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The actual Y component met by an original S3 line has a concrete bond
to an original lower component satisfying G's two-boundary test. -/
theorem q1215_actual_S3_Y_crossing_counted
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (sel : Definition1212Upper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (forestLower : M.IsForestIn hbond (R.atomsAtThin lower))
    (p : M.Line) (selected : p ∈ c1215S3 sel lower)
    (a : M.AtomIn (R.atomsThinIcc lower sel.zetaZero))
    (aY : a.val ∈ proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow)
      sel.lineSet (some lower) sel.zetaU) (onLine : M.AtomOnLine a.val p) :
    let Y := proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
    ∃ c : M.BondComponent (R.atomsAtThin lower), ∃ e : M.BondEdge,
      hbond.parentAtom e ∈ Y ∧ hbond.childAtom e ∈ M.componentOfClass (R.atomsAtThin lower) c ∧
      tc15AttachedTo M hbond Y e p ∧
      2 ≤ (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
        (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU)).card := by
  intro Y
  let D := R.atomsAtThin lower
  let I := R.atomsThinIoo lower sel.zetaU
  let W := R.atomsAtThin sel.zetaU ∪ I
  let B := R.atomsThinIcc lower sel.zetaZero
  let J := M.connectedComponentAtomsAt Y ⟨a.val, aY⟩
  have inY : J ⊆ Y := M.connectedComponentAtomsAt_subset Y _
  have yMiddle : Y ⊆ I := proposition1213Y_subset R hbond (data.linesCrossingAt sel.layerBelow)
    sel.lineSet (some lower) sel.zetaU
  have inside : J ⊆ I := Finset.Subset.trans inY yMiddle
  have center : a.val ∈ J := M.anchor_mem_connectedComponentAtomsAt Y _
  have lowerUpper : lower.Lt sel.zetaU := by
    have info := (R.mem_atomsThinIcc lower sel.zetaZero a.val).mp a.property
    exact ThinLayer.lt_of_le_of_lt (ThinLayer.le_trans info.2.1 info.2.2) sel.zetaZero_lt
  have disjoint : Disjoint D W := by
    apply Finset.disjoint_left.mpr
    intro b bD bW
    have low := ((R.mem_atomsAtThin lower b).mp bD).2
    have strict : lower.Lt (R.thinLayer b) := by
      rcases Finset.mem_union.mp bW with atUpper | middle
      · rw [((R.mem_atomsAtThin sel.zetaU b).mp atUpper).2]
        exact lowerUpper
      · exact ((R.mem_atomsThinIoo lower sel.zetaU b).mp middle).2.1
    rw [low] at strict
    exact ThinLayer.lt_irrefl lower strict
  have closedJ : ∀ x ∈ J, ∀ y ∈ I, M.BondAdjacent x y → y ∈ J := by
    intro x xJ y yI adjacent
    have yY := q1213_actual_Y_component_closed R hbond (data.linesCrossingAt sel.layerBelow)
      sel.lineSet (some lower) sel.zetaU x (inY xJ) y yI adjacent
    obtain ⟨_, toX⟩ := (M.mem_connectedComponentAtomsAt Y ⟨a.val, aY⟩ x).mp xJ
    exact (M.mem_connectedComponentAtomsAt Y ⟨a.val, aY⟩ y).mpr
      ⟨yY, Relation.EqvGen.trans _ _ _ toX (Relation.EqvGen.rel _ _ adjacent)⟩
  have good : ∃ c : M.BondComponent D, (M.udBondsBetween hbond (M.componentOfClass D c) J).Nonempty ∧
      2 ≤ (M.udBondsBetween hbond (M.componentOfClass D c) W).card := by
    by_contra absent
    have one : ∀ c : M.BondComponent D, (M.udBondsBetween hbond (M.componentOfClass D c) J).Nonempty →
        (M.udBondsBetween hbond (M.componentOfClass D c) W).card ≤ 1 := by
      intro c attached
      have failed : ¬ 2 ≤ (M.udBondsBetween hbond (M.componentOfClass D c) W).card :=
        fun counted => absent ⟨c, attached, counted⟩
      omega
    let A := q1215AttachedLowerPart hbond D J
    have forestJ := M.opt1_isForestIn_of_subset hbond inY
      (q1213_actual_Y_isForest R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU)
    have forest := q1215_attached_lower_union_forest hbond D J W disjoint
      (Finset.Subset.trans inside Finset.subset_union_right) forestLower forestJ one
    have unionClosed := q1215_attached_lower_union_closed hbond D I J W disjoint
      Finset.subset_union_right inside closedJ one
    have bandInside : B ⊆ D ∪ I := by
      intro b bB
      by_cases bD : b ∈ D
      · exact Finset.mem_union_left _ bD
      · exact Finset.mem_union_right _ (tc15_sdiff_subset_atomsThinIoo R sel.zetaZero_lt
          (Finset.mem_sdiff.mpr ⟨bB, bD⟩))
    have closed : ∀ x ∈ A ∪ J, ∀ y ∈ B, M.BondAdjacent x y → y ∈ A ∪ J := by
      intro x xUnion y yB adjacent
      exact unionClosed x xUnion y (bandInside yB) adjacent
    have componentInside : M.connectedComponentAtomsAt B a ⊆ A ∪ J := by
      intro b member
      obtain ⟨bB, joined⟩ := (M.mem_connectedComponentAtomsAt B a b).mp member
      exact (M.opt1_mem_of_sameBondComponent closed joined).mp (Finset.mem_union_right _ center)
    have componentForest := M.opt1_isForestIn_of_subset hbond componentInside forest
    have convex : M.r105LineConvex B := by
      apply q1213_actual_thin_line_convex R path empty ordered _ (fun z => lower.Le z ∧ z.Le sel.zetaZero)
      · exact fun b => R.mem_atomsThinIcc lower sel.zetaZero b
      · intro z x u zLower uUpper zx xu
        exact ⟨ThinLayer.le_trans zLower.1 zx, ThinLayer.le_trans xu uUpper.2⟩
    have sameLine := M.r105Remark105i path convex
    rcases ((c1215mem_S3 sel lower p).mp selected).2 with cycle | partner
    · obtain ⟨b, bLine, cyclic⟩ := cycle
      have equal := M.connectedComponentAtomsAt_eq_of_same B (sameLine p a b onLine bLine)
      rw [← equal] at cyclic
      exact (M.isForestIn_iff_not_isCyclic hbond _).mp componentForest cyclic
    · obtain ⟨q, qCross, qNotS1, different, x, b, xB, bB, xLine, bLine, joined⟩ := partner
      have toB := Relation.EqvGen.trans _ _ _ (sameLine p a ⟨x, xB⟩ onLine xLine) joined
      have bUnion := (M.opt1_mem_of_sameBondComponent closed toB).mp (Finset.mem_union_right _ center)
      have meetsJ : M.LineIntersectsAtomSet J q := by
        rcases Finset.mem_union.mp bUnion with bA | bJ
        · exact q1215_actual_attached_lower_line_returns R path hbond empty ordered lower sel.zetaU lowerUpper J
            (Finset.Subset.trans inside Finset.subset_union_right) one q ⟨b, bA, bLine⟩
            (q1215_not_S1_meets_upper_middle sel lower
              (q1215_S3_lower_physical_lt sel lower p selected) q qCross qNotS1)
        · exact ⟨b, bJ, bLine⟩
      have pCross := definition1212LineSet_subset data R sel.layerBelow sel.layerOne sel.thinIndex
        (c1215S2_subset_lineSet sel lower (c1215S3_subset_S2 sel lower selected))
      have unique := q1213_actual_Y_meets_unique_line R hbond (data.linesCrossingAt sel.layerBelow)
        sel.lineSet (data.linesCrossingAt sel.layerBelow) (Finset.Subset.refl _) (some lower) sel.zetaU
      exact different (unique ⟨a.val, aY⟩ p q pCross qCross ⟨a.val, center, onLine⟩ meetsJ).symm
  obtain ⟨c, ⟨e, boundary⟩, counted⟩ := good
  have oriented : hbond.parentAtom e ∈ J ∧ hbond.childAtom e ∈ M.componentOfClass D c := by
    rcases (M.ud_mem_udBondsBetween hbond _ J e).mp boundary with ⟨parentD, childJ⟩ | desired
    · have order := ordered _ _ ⟨e.val, hbond.parentVia_endpoints e⟩
      rw [((R.mem_atomsAtThin lower _).mp (M.componentOfClass_subset D c parentD)).2] at order
      have strict := ((R.mem_atomsThinIoo lower sel.zetaU _).mp (inside childJ)).2.1
      exact False.elim (ThinLayer.lt_irrefl lower (ThinLayer.lt_of_lt_of_le strict order))
    · exact desired
  have parentY := inY oriented.1
  refine ⟨c, e, parentY, oriented.2, Or.inr ⟨parentY, a.val, ?_, onLine⟩, counted⟩
  obtain ⟨_, toParent⟩ := (M.mem_connectedComponentAtomsAt Y ⟨a.val, aY⟩ _).mp oriented.1
  exact (M.mem_connectedComponentAtomsAt Y ⟨hbond.parentAtom e, parentY⟩ a.val).mpr
    ⟨aY, Relation.EqvGen.symm _ _ toParent⟩

end Boltzmann.Molecule.RawIncidence
