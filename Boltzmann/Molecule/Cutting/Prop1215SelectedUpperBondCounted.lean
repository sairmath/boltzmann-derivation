module

public import Boltzmann.Molecule.Cutting.Prop1215OneBoundaryLineOwner
public import Boltzmann.Molecule.Cutting.Prop1215SelectedLineTarget
public import Boltzmann.Molecule.Cutting.Prop1215SelectedComponentLower

/-!
# Direct upper crossings on S3 enter original counted lower components

A lower component with a single boundary bond going directly to the upper
thin layer is closed inside the selected lower band. Its forest excludes
the cyclic S3 alternative. In the other-line alternative, the partner
line meets the upper-or-middle target, so its exit has to be that same
boundary bond. Its owner would then be the selected line, a contradiction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

private theorem lower_component_closed
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper zero : ThinLayer data.bounds) (zeroLt : zero.Lt upper)
    (c : M.BondComponent (R.atomsAtThin lower)) (e : M.BondEdge)
    (parent : hbond.parentAtom e ∈ R.atomsAtThin upper)
    (single : M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
      (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) = {e}) :
    ∀ x ∈ M.componentOfClass (R.atomsAtThin lower) c,
      ∀ y ∈ R.atomsThinIcc lower zero, M.BondAdjacent x y →
        y ∈ M.componentOfClass (R.atomsAtThin lower) c := by
  intro x xComp y yBand adjacent
  obtain ⟨xLower, xClass⟩ := (M.mem_componentOfClass _ c x).mp xComp
  by_cases yLower : y ∈ R.atomsAtThin lower
  · exact (M.mem_componentOfClass _ c y).mpr ⟨yLower,
      ((M.bondComponentMk_eq_iff _ ⟨y, yLower⟩ ⟨x, xLower⟩).mpr
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ adjacent))).trans xClass⟩
  have yMiddle := tc15_sdiff_subset_atomsThinIoo R zeroLt (Finset.mem_sdiff.mpr ⟨yBand, yLower⟩)
  have xThin := ((R.mem_atomsAtThin lower x).mp xLower).2
  rcases adjacent with xy | yx
  · have order := ordered x y xy
    rw [xThin] at order
    exact False.elim (ThinLayer.lt_irrefl lower (ThinLayer.lt_of_lt_of_le
      ((R.mem_atomsThinIoo lower upper y).mp yMiddle).2.1 order))
  · obtain ⟨edge, via⟩ := yx
    let f : M.BondEdge := ⟨edge, via.1⟩
    have fBoundary := (M.ud_mem_udBondsBetween hbond _ _ f).mpr (Or.inr
      ⟨(hbond.eq_parentAtom_of_parentVia via) ▸ Finset.mem_union_right (R.atomsAtThin upper) yMiddle,
        (hbond.eq_childAtom_of_parentVia via) ▸ xComp⟩)
    rw [single] at fBoundary
    have equal : f = e := Finset.mem_singleton.mp fBoundary
    have yEq : y = hbond.parentAtom e := (hbond.eq_parentAtom_of_parentVia via).trans
      (congrArg hbond.parentAtom equal)
    have yUpper := ((R.mem_atomsAtThin upper _).mp parent).2
    have yLE := ((R.mem_atomsThinIcc lower zero y).mp yBand).2.2
    rw [yEq, yUpper] at yLE
    exact False.elim (ThinLayer.lt_irrefl upper (ThinLayer.lt_of_le_of_lt yLE zeroLt))

/-- An original S3 bond going directly from the upper thin layer to a
forest lower component forces that component to satisfy G's original
two-boundary-bond test. All alternatives come from original S3 itself. -/
theorem q1215_actual_S3_upper_crossing_counted
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (sel : Definition1212Upper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (forestLower : M.IsForestIn hbond (R.atomsAtThin lower))
    (p : M.Line) (selected : p ∈ c1215S3 sel lower)
    (c : M.BondComponent (R.atomsAtThin lower)) (e : M.BondEdge)
    (owner : M.lineOfEdge e.val = p)
    (parent : hbond.parentAtom e ∈ R.atomsAtThin sel.zetaU)
    (child : hbond.childAtom e ∈ M.componentOfClass (R.atomsAtThin lower) c) :
    2 ≤ (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
      (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU)).card := by
  let B := R.atomsThinIcc lower sel.zetaZero
  let H := M.componentOfClass (R.atomsAtThin lower) c
  have lowerZero : lower.Le sel.zetaZero := by
    have selectedS2 := c1215S3_subset_S2 sel lower selected
    have meets : M.LineIntersectsAtomSet B p := by
      have candidate := ((c1215mem_connectedSet sel lower p).mp
        ((c1215mem_S2 sel lower p).mp selectedS2).1).2
      rcases candidate with ⟨a, aLine, _⟩ | ⟨_, _, _, a, _, aB, _, aLine, _, _⟩
      · exact ⟨a.val, a.property, aLine⟩
      · exact ⟨a, aB, aLine⟩
    obtain ⟨a, aB, _⟩ := meets
    have info := (R.mem_atomsThinIcc lower sel.zetaZero a).mp aB
    exact ThinLayer.le_trans info.2.1 info.2.2
  have lowerUpper := ThinLayer.lt_of_le_of_lt lowerZero sel.zetaZero_lt
  have childLower := M.componentOfClass_subset _ c child
  have childInfo := (R.mem_atomsAtThin lower _).mp childLower
  have childBand : hbond.childAtom e ∈ B := by
    apply (R.mem_atomsThinIcc lower sel.zetaZero _).mpr
    rw [childInfo.2]
    exact ⟨childInfo.1, ThinLayer.le_refl _, lowerZero⟩
  let anchor : M.AtomIn B := ⟨hbond.childAtom e, childBand⟩
  have onLine : M.AtomOnLine anchor.val p := by
    rw [← owner]
    exact (M.parentVia_atomsOnLine (hbond.parentVia_endpoints e)).2
  by_contra notCounted
  have single := q1215_noncounted_lower_boundary_singleton R hbond lower sel.zetaU
    ∅ (Finset.empty_subset _) c e (Finset.mem_union_left _ parent) child notCounted
  have closed := lower_component_closed ordered lower sel.zetaU sel.zetaZero sel.zetaZero_lt c e parent single
  have componentInside : M.connectedComponentAtomsAt B anchor ⊆ H := by
    intro a member
    obtain ⟨aB, joined⟩ := (M.mem_connectedComponentAtomsAt B anchor a).mp member
    exact (M.opt1_mem_of_sameBondComponent closed joined).mp child
  have forest := M.opt1_isForestIn_of_subset hbond
    (Finset.Subset.trans componentInside (M.componentOfClass_subset _ c)) forestLower
  have convex : M.r105LineConvex B := by
    apply q1213_actual_thin_line_convex R path empty ordered _ (fun z => lower.Le z ∧ z.Le sel.zetaZero)
    · exact fun a => R.mem_atomsThinIcc lower sel.zetaZero a
    · intro z x u zLower uUpper zx xu
      exact ⟨ThinLayer.le_trans zLower.1 zx, ThinLayer.le_trans xu uUpper.2⟩
  have sameLine := M.r105Remark105i path convex
  rcases ((c1215mem_S3 sel lower p).mp selected).2 with cycle | partner
  · obtain ⟨a, aLine, cycle⟩ := cycle
    have equal := M.connectedComponentAtomsAt_eq_of_same B (sameLine p anchor a onLine aLine)
    rw [← equal] at cycle
    exact (M.isForestIn_iff_not_isCyclic hbond _).mp forest cycle
  · obtain ⟨q, qCross, qNotS1, different, a, b, aB, bB, aLine, bLine, joined⟩ := partner
    have toA := sameLine p anchor ⟨a, aB⟩ onLine aLine
    have toB := Relation.EqvGen.trans _ _ _ toA joined
    have bComp := (M.opt1_mem_of_sameBondComponent closed toB).mp child
    have boundary := (M.ud_mem_udBondsBetween hbond H
      (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU) e).mpr
      (Or.inr ⟨Finset.mem_union_left _ parent, child⟩)
    have one : (M.udBondsBetween hbond H
        (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU)).card ≤ 1 := by
      rw [single]
      simp
    have target := q1215_not_S1_meets_upper_middle sel lower
      (q1215_S3_lower_physical_lt sel lower p selected) q qCross qNotS1
    have line := q1215_one_boundary_lower_component_line_owner R path hbond empty ordered lower sel.zetaU
      lowerUpper c e boundary one q ⟨b, bComp, bLine⟩ target
    exact different (line.symm.trans owner)

end Boltzmann.Molecule.RawIncidence
