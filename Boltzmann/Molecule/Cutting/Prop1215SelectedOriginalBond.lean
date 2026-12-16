module

public import Boltzmann.Molecule.Cutting.Prop1215SelectedComponentLower
public import Boltzmann.Molecule.Cutting.Prop1215SelectedLineCrossing

/-!
# Every original S3 line supplies an original upper-to-lower bond

A line missing the strict middle supplies its own direct crossing bond.
Otherwise its middle atom belongs to actual Y and its original closed-band
component meets the lower layer. Closure of that Y component forces an
original bond into the lower layer. Thus the candidate has the original
printed line attachment, without assuming an entry-path or a bond witness.
This is the source candidate, not yet its post-cleanup lower survival.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

private theorem middle_bond
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (sel : Definition1212Upper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (Y : Finset M.Atom) (subset : Y ⊆ R.atomsThinIoo lower sel.zetaU)
    (closed : tc15YComponentClosed M R lower sel.zetaU Y)
    (p : M.Line) (a : M.AtomIn (R.atomsThinIcc lower sel.zetaZero))
    (aY : a.val ∈ Y) (onLine : M.AtomOnLine a.val p)
    (d : M.AtomIn (R.atomsThinIcc lower sel.zetaZero)) (dLower : d.val ∈ R.atomsAtThin lower)
    (joined : M.SameBondComponentWithin (R.atomsThinIcc lower sel.zetaZero) a d) :
    ∃ e : M.BondEdge, hbond.parentAtom e ∈ Y ∧ hbond.childAtom e ∈ R.atomsAtThin lower ∧
      tc15AttachedTo M hbond Y e p := by
  let B := R.atomsThinIcc lower sel.zetaZero
  let component := M.connectedComponentAtomsAt Y ⟨a.val, aY⟩
  have insideY : component ⊆ Y := M.connectedComponentAtomsAt_subset Y _
  have center : a.val ∈ component := M.anchor_mem_connectedComponentAtomsAt Y _
  have boundary : (M.udBondsBetween hbond component (R.atomsAtThin lower)).Nonempty := by
    by_contra absent
    have unionClosed : ∀ x ∈ component ∩ B, ∀ y ∈ B, M.BondAdjacent x y → y ∈ component ∩ B := by
      intro x xMember y yB adjacent
      obtain ⟨xComp, _⟩ := Finset.mem_inter.mp xMember
      refine Finset.mem_inter.mpr ⟨?_, yB⟩
      by_cases yLower : y ∈ R.atomsAtThin lower
      · exfalso
        apply absent
        rcases adjacent with ⟨e, via⟩ | ⟨e, via⟩
        · let bond : M.BondEdge := ⟨e, via.1⟩
          refine ⟨bond, (M.ud_mem_udBondsBetween hbond component _ bond).mpr (Or.inl ?_)⟩
          exact ⟨(hbond.eq_parentAtom_of_parentVia via) ▸ xComp, (hbond.eq_childAtom_of_parentVia via) ▸ yLower⟩
        · let bond : M.BondEdge := ⟨e, via.1⟩
          refine ⟨bond, (M.ud_mem_udBondsBetween hbond component _ bond).mpr (Or.inr ?_)⟩
          exact ⟨(hbond.eq_parentAtom_of_parentVia via) ▸ yLower, (hbond.eq_childAtom_of_parentVia via) ▸ xComp⟩
      · have yMiddle := tc15_sdiff_subset_atomsThinIoo R sel.zetaZero_lt (Finset.mem_sdiff.mpr ⟨yB, yLower⟩)
        have yY := closed x (insideY xComp) y yMiddle adjacent
        obtain ⟨_, toX⟩ := (M.mem_connectedComponentAtomsAt Y ⟨a.val, aY⟩ x).mp xComp
        exact (M.mem_connectedComponentAtomsAt Y ⟨a.val, aY⟩ y).mpr
          ⟨yY, Relation.EqvGen.trans _ _ _ toX (Relation.EqvGen.rel _ _ adjacent)⟩
    have dComp := (Finset.mem_inter.mp ((M.opt1_mem_of_sameBondComponent unionClosed joined).mp
      (Finset.mem_inter.mpr ⟨center, a.property⟩))).1
    have low := ((R.mem_atomsThinIoo lower sel.zetaU d.val).mp (subset (insideY dComp))).2.1
    rw [((R.mem_atomsAtThin lower d.val).mp dLower).2] at low
    exact ThinLayer.lt_irrefl lower low
  obtain ⟨e, eBoundary⟩ := boundary
  have oriented : hbond.parentAtom e ∈ component ∧ hbond.childAtom e ∈ R.atomsAtThin lower := by
    rcases (M.ud_mem_udBondsBetween hbond component _ e).mp eBoundary with good | ⟨parentLower, childComp⟩
    · exact good
    · have le := ordered _ _ ⟨e.val, hbond.parentVia_endpoints e⟩
      rw [((R.mem_atomsAtThin lower _).mp parentLower).2] at le
      have lt := ((R.mem_atomsThinIoo lower sel.zetaU _).mp (subset (insideY childComp))).2.1
      exact False.elim (ThinLayer.lt_irrefl lower (ThinLayer.lt_of_lt_of_le lt le))
  have parentY := insideY oriented.1
  refine ⟨e, parentY, oriented.2, Or.inr ⟨parentY, a.val, ?_, onLine⟩⟩
  obtain ⟨_, toParent⟩ := (M.mem_connectedComponentAtomsAt Y ⟨a.val, aY⟩ _).mp oriented.1
  exact (M.mem_connectedComponentAtomsAt Y ⟨hbond.parentAtom e, parentY⟩ a.val).mpr
    ⟨aY, Relation.EqvGen.symm _ _ toParent⟩

/-- Each original S3 line supplies a concrete original bond from the
upper target to the lower layer, with the printed attachment to that line. -/
theorem q1215_actual_S3_original_attached_bond
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212Upper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (p : M.Line) (selected : p ∈ c1215S3 sel lower) :
    let Y := proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
    ∃ e : M.BondEdge, hbond.parentAtom e ∈ R.atomsAtThin sel.zetaU ∪ Y ∧
      hbond.childAtom e ∈ R.atomsAtThin lower ∧ tc15AttachedTo M hbond Y e p := by
  intro Y
  have selectedS2 := c1215S3_subset_S2 sel lower selected
  have pSelected := c1215S2_subset_lineSet sel lower selectedS2
  have meetsUpper : M.LineIntersectsAtomSet (R.atomsAtThin sel.zetaU) p := (Finset.mem_filter.mp pSelected).2
  have meetsBand : M.LineIntersectsAtomSet (R.atomsThinIcc lower sel.zetaZero) p := by
    have candidate := ((c1215mem_connectedSet sel lower p).mp ((c1215mem_S2 sel lower p).mp selectedS2).1).2
    rcases candidate with ⟨a, aLine, _⟩ | ⟨_, _, _, a, _, aB, _, aLine, _, _⟩
    · exact ⟨a.val, a.property, aLine⟩
    · exact ⟨a, aB, aLine⟩
  by_cases meetsMiddle : M.LineIntersectsAtomSet (R.atomsThinIoo lower sel.zetaU) p
  · obtain ⟨a, aMiddle, aLine⟩ := meetsMiddle
    have info := (R.mem_atomsThinIoo lower sel.zetaU a).mp aMiddle
    have aBand : a ∈ R.atomsThinIcc lower sel.zetaZero :=
      (R.mem_atomsThinIcc lower sel.zetaZero a).mpr ⟨info.1, ThinLayer.le_of_lt info.2.1,
        layerSelection_le_zetaZero_of_lt sel.layerBelow_succ (Nat.lt_succ_of_le (cap a)) info.2.2⟩
    have aY : a ∈ Y := q1213_actual_Y_captures_S3 sel cap lower p selected a aMiddle aLine
    obtain ⟨d, dLower, joined⟩ := q1215_actual_S3_component_meets_lower path empty ordered cap sel lower p selected ⟨a, aBand⟩ aLine
    obtain ⟨e, parentY, childLower, attached⟩ := middle_bond ordered sel lower Y
      (proposition1213Y_subset R hbond _ _ _ _)
      (q1213_actual_Y_component_closed R hbond _ _ _ _) p ⟨a, aBand⟩ aY aLine d dLower joined
    exact ⟨e, Finset.mem_union_right _ parentY, childLower, attached⟩
  · obtain ⟨a, aBand, aLine⟩ := meetsBand
    have info := (R.mem_atomsThinIcc lower sel.zetaZero a).mp aBand
    have loHi := ThinLayer.lt_of_le_of_lt (ThinLayer.le_trans info.2.1 info.2.2) sel.zetaZero_lt
    have aLower : a ∈ R.atomsAtThin lower := by
      by_contra absent
      exact meetsMiddle ⟨a, tc15_sdiff_subset_atomsThinIoo R sel.zetaZero_lt
        (Finset.mem_sdiff.mpr ⟨aBand, absent⟩), aLine⟩
    obtain ⟨e, eLine, childLower, parentUpper⟩ := q1215_actual_line_crosses_from_lower_to_upper R path hbond
      empty ordered lower sel.zetaU loHi p ⟨a, aLower, aLine⟩ meetsUpper meetsMiddle
    exact ⟨e, Finset.mem_union_left _ parentUpper, childLower, Or.inl eLine⟩

end Boltzmann.Molecule.RawIncidence
