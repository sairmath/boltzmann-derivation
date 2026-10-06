module

public import Boltzmann.Estimates.Prop1215ThinSelectionCountingCore
public import Boltzmann.Molecule.Cutting.Prop1213SelectedLineCapture
public import Boltzmann.Molecule.Cutting.Prop1215SelectedLineTarget
public import Boltzmann.Molecule.Cutting.Prop1215SelectedUpperBondCounted
public import Boltzmann.Molecule.Cutting.Prop1215SelectedYBondCounted
public import Boltzmann.Molecule.Cutting.Prop1215SelectedGoodBondFamily
public import Boltzmann.Molecule.Cutting.Prop1215ActualSelectedLines

/-!
# The same selected good bonds from thin combinatorial hypotheses

Replay the original S3 capture, physical separation, counted lower-neighbour
and injective bond-family proofs using only their thin hypotheses. All
underlying path, component, forest and actual incidence results are reused.
No positive-only density selector is required by these geometric arguments.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

section Prop1213SelectedLineCapture

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

private theorem middle_interval
    (sel : q1215ThinUpper data hbond R gamma K)
    (cap : ∀ a, R.index a ≤ gamma + 1) (lower : ThinLayer data.bounds) :
    R.atomsThinIoo lower sel.zetaU = ∅ ∨
      ∃ eta ∈ c1215AboveSet data.bounds gamma lower sel.zetaZero,
        R.atomsThinIoo lower sel.zetaU = R.atomsThinIcc eta sel.zetaZero := by
  let candidates := c1215AboveSet data.bounds gamma lower sel.zetaZero
  have admissible {a : M.Atom} (lo : lower.Lt (R.thinLayer a))
      (hi : (R.thinLayer a).Lt sel.zetaU) : R.thinLayer a ∈ candidates := by
    have bounded : (R.thinLayer a).index < gamma + 2 := Nat.lt_succ_of_le (cap a)
    exact (c1215mem_aboveSet _ _ _ _ _).mpr ⟨bounded, lo,
      layerSelection_le_zetaZero_of_lt sel.layerBelow_succ bounded hi⟩
  by_cases nonempty : candidates.Nonempty
  · obtain ⟨eta, selected, minimal⟩ := Finset.exists_min_image candidates
      (fun x => layerSelectionThinCount data.bounds gamma x) nonempty
    have info := (c1215mem_aboveSet _ _ _ _ eta).mp selected
    refine Or.inr ⟨eta, selected, ?_⟩
    ext a
    rw [R.mem_atomsThinIoo, R.mem_atomsThinIcc]
    constructor
    · rintro ⟨alive, lo, hi⟩
      have member := admissible lo hi
      refine ⟨alive, ?_, ((c1215mem_aboveSet _ _ _ _ _).mp member).2.2⟩
      by_contra absent
      have less : (R.thinLayer a).Lt eta := by
        by_contra notLess
        exact absent ((ThinLayer.not_lt_iff_le _ _).mp notLess)
      exact (not_lt_of_ge (minimal _ member))
        (layerSelectionThinCount_lt data.bounds gamma less info.1)
    · rintro ⟨alive, lo, hi⟩
      exact ⟨alive, ThinLayer.lt_of_lt_of_le info.2.1 lo,
        ThinLayer.lt_of_le_of_lt hi sel.zetaZero_lt⟩
  · refine Or.inl (Finset.eq_empty_of_forall_notMem ?_)
    intro a member
    have info := (R.mem_atomsThinIoo lower sel.zetaU a).mp member
    exact nonempty ⟨R.thinLayer a, admissible info.2.1 info.2.2⟩

theorem q1215Core_q1213_actual_Y_captures_S2
    (sel : q1215ThinUpper data hbond R gamma K)
    (cap : ∀ a, R.index a ≤ gamma + 1) (lower : ThinLayer data.bounds) :
    tc15YCapturesLine M R lower sel.zetaU
      (proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU)
      (q1215CoreS2 sel lower) := by
  intro p pS2 a aMiddle aLine
  rcases middle_interval sel cap lower with empty | ⟨eta, etaAbove, interval⟩
  · rw [empty] at aMiddle
    exact False.elim (Finset.notMem_empty a aMiddle)
  have pSelected := q1215CoreS2_subset_lineSet sel lower pS2
  have absent := ((q1215Coremem_S2 sel lower p).mp pS2).2 eta etaAbove
  have noCycle : ¬ M.LineConnectedToCycleWithin hbond (R.atomsThinIoo lower sel.zetaU) p := by
    intro cycle
    apply absent
    apply (q1215Coremem_connectedSet sel eta p).mpr
    exact ⟨pSelected, Or.inl (interval ▸ cycle)⟩
  have noOther : ∀ q ∈ data.linesCrossingAt sel.layerBelow, q ≠ p →
      ¬ M.LinesConnectedVia (R.atomsThinIoo lower sel.zetaU) p q := by
    intro q qCross different joined
    apply absent
    apply (q1215Coremem_connectedSet sel eta p).mpr
    exact ⟨pSelected, Or.inr ⟨q, qCross, different, interval ▸ joined⟩⟩
  let middle := R.atomsThinIoo lower sel.zetaU
  let c := M.atomBondComponent middle ⟨a, aMiddle⟩
  let component := M.componentOfClass middle c
  have aComp : a ∈ component := (M.mem_componentOfClass middle c a).mpr ⟨aMiddle, rfl⟩
  have selected : proposition1213IsYComponent hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet component := by
    constructor
    · refine ⟨p, pSelected, ?_⟩
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_filter.mpr ⟨definition1212LineSet_subset data R sel.layerBelow sel.layerOne sel.thinIndex pSelected,
        ⟨a, aComp, aLine⟩⟩, ?_⟩
      intro q qMember
      obtain ⟨qCross, b, bComp, bLine⟩ := Finset.mem_filter.mp qMember
      by_contra different
      obtain ⟨bMiddle, bClass⟩ := (M.mem_componentOfClass middle c b).mp bComp
      exact noOther q qCross different ⟨a, b, aMiddle, bMiddle, aLine, bLine,
        (M.bondComponentMk_eq_iff middle _ _).mp bClass.symm⟩
    · intro cycle
      apply noCycle
      refine ⟨⟨a, aMiddle⟩, aLine, ?_⟩
      have eq : M.connectedComponentAtomsAt middle ⟨a, aMiddle⟩ = component := by
        ext b
        rw [M.mem_connectedComponentAtomsAt, M.mem_componentOfClass]
        constructor
        · rintro ⟨inside, same⟩
          exact ⟨inside, (M.bondComponentMk_eq_iff middle _ _).mpr (Relation.EqvGen.symm _ _ same)⟩
        · rintro ⟨inside, same⟩
          exact ⟨inside, Relation.EqvGen.symm _ _ ((M.bondComponentMk_eq_iff middle _ _).mp same)⟩
      rw [eq]
      exact cycle
  rw [proposition1213Y, Finset.mem_biUnion]
  exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, selected⟩, aComp⟩

theorem q1215Core_q1213_actual_Y_captures_S3
    (sel : q1215ThinUpper data hbond R gamma K)
    (cap : ∀ a, R.index a ≤ gamma + 1) (lower : ThinLayer data.bounds) :
    tc15YCapturesLine M R lower sel.zetaU
      (proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU)
      (q1215CoreS3 sel lower) := by
  intro p selected
  exact q1215Core_q1213_actual_Y_captures_S2 sel cap lower p (q1215CoreS3_subset_S2 sel lower selected)


end Prop1213SelectedLineCapture

section Prop1215SelectedLineTarget

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

theorem q1215Core_q1215_S3_lower_physical_lt
    (sel : q1215ThinUpper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (p : M.Line) (selected : p ∈ q1215CoreS3 sel lower) : lower.layer.val < sel.layerOne.val := by
  have selectedS2 := q1215CoreS3_subset_S2 sel lower selected
  have pSelected := q1215CoreS2_subset_lineSet sel lower selectedS2
  have meets : M.LineIntersectsAtomSet (R.atomsThinIcc lower sel.zetaZero) p := by
    have candidate := ((q1215Coremem_connectedSet sel lower p).mp ((q1215Coremem_S2 sel lower p).mp selectedS2).1).2
    rcases candidate with ⟨a, aLine, _⟩ | ⟨_, _, _, a, _, aB, _, aLine, _, _⟩
    · exact ⟨a.val, a.property, aLine⟩
    · exact ⟨a, aB, aLine⟩
  obtain ⟨a, aBand, aLine⟩ := meets
  have info := (R.mem_atomsThinIcc lower sel.zetaZero a).mp aBand
  have thinLt := ThinLayer.lt_of_le_of_lt info.2.2 sel.zetaZero_lt
  have atomBelow : (data.atomLayer a).val < sel.layerOne.val := by
    have alternatives : (data.atomLayer a).val < sel.layerOne.val ∨
        (data.atomLayer a).val = sel.layerOne.val ∧ R.index a < sel.thinIndex := thinLt
    by_contra absent
    have layerEq : data.atomLayer a = sel.layerOne := Subtype.ext (by omega)
    have indexLt : R.index a < sel.thinIndex := by omega
    have atThin : a ∈ R.atomsAtThin (ThinLayer.mk sel.layerOne (R.index a)) := by
      apply (R.mem_atomsAtThin _ a).mpr
      refine ⟨info.1, ?_⟩
      change ThinLayer.mk (data.atomLayer a) (R.index a) = _
      rw [layerEq]
    have avoided : ∀ k < sel.thinIndex,
        ¬ M.LineIntersectsAtomSet (R.atomsAtThin (ThinLayer.mk sel.layerOne k)) p :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp pSelected).1).2
    exact avoided (R.index a) indexLt ⟨a, atThin, aLine⟩
  have lowerLE := info.2.1
  change lower.layer.val < (data.atomLayer a).val ∨
    lower.layer.val = (data.atomLayer a).val ∧ lower.index ≤ R.index a at lowerLE
  omega

theorem q1215Core_q1215_not_S1_meets_upper_middle
    (sel : q1215ThinUpper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (below : lower.layer.val < sel.layerOne.val)
    (q : M.Line) (crossing : q ∈ data.linesCrossingAt sel.layerBelow) (outside : q ∉ q1215CoreS1 sel) :
    M.LineIntersectsAtomSet (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU) q := by
  have notAvoided : ¬ ∀ k < sel.thinIndex + 1,
      ¬ M.LineIntersectsAtomSet (R.atomsAtThin (ThinLayer.mk sel.layerOne k)) q := by
    intro avoids
    exact outside (Finset.mem_filter.mpr ⟨crossing, avoids⟩)
  push Not at notAvoided
  obtain ⟨k, bounded, a, atThin, onLine⟩ := notAvoided
  refine ⟨a, ?_, onLine⟩
  by_cases equal : k = sel.thinIndex
  · subst k
    exact Finset.mem_union_left _ atThin
  · have info := (R.mem_atomsAtThin (ThinLayer.mk sel.layerOne k) a).mp atThin
    apply Finset.mem_union_right
    apply (R.mem_atomsThinIoo lower sel.zetaU a).mpr
    refine ⟨info.1, ?_, ?_⟩
    · rw [info.2]
      exact Or.inl below
    · rw [info.2]
      exact Or.inr ⟨rfl, by change k < sel.thinIndex; omega⟩


end Prop1215SelectedLineTarget

section Prop1215SelectedUpperBondCounted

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

theorem q1215Core_q1215_actual_S3_upper_crossing_counted
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (sel : q1215ThinUpper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (forestLower : M.IsForestIn hbond (R.atomsAtThin lower))
    (p : M.Line) (selected : p ∈ q1215CoreS3 sel lower)
    (c : M.BondComponent (R.atomsAtThin lower)) (e : M.BondEdge)
    (owner : M.lineOfEdge e.val = p)
    (parent : hbond.parentAtom e ∈ R.atomsAtThin sel.zetaU)
    (child : hbond.childAtom e ∈ M.componentOfClass (R.atomsAtThin lower) c) :
    2 ≤ (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
      (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU)).card := by
  let B := R.atomsThinIcc lower sel.zetaZero
  let H := M.componentOfClass (R.atomsAtThin lower) c
  have lowerZero : lower.Le sel.zetaZero := by
    have selectedS2 := q1215CoreS3_subset_S2 sel lower selected
    have meets : M.LineIntersectsAtomSet B p := by
      have candidate := ((q1215Coremem_connectedSet sel lower p).mp
        ((q1215Coremem_S2 sel lower p).mp selectedS2).1).2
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
  rcases ((q1215Coremem_S3 sel lower p).mp selected).2 with cycle | partner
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
    have target := q1215Core_q1215_not_S1_meets_upper_middle sel lower
      (q1215Core_q1215_S3_lower_physical_lt sel lower p selected) q qCross qNotS1
    have line := q1215_one_boundary_lower_component_line_owner R path hbond empty ordered lower sel.zetaU
      lowerUpper c e boundary one q ⟨b, bComp, bLine⟩ target
    exact different (line.symm.trans owner)


end Prop1215SelectedUpperBondCounted

section Prop1215SelectedYBondCounted

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

theorem q1215Core_q1215_actual_S3_Y_crossing_counted
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (sel : q1215ThinUpper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (forestLower : M.IsForestIn hbond (R.atomsAtThin lower))
    (p : M.Line) (selected : p ∈ q1215CoreS3 sel lower)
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
    rcases ((q1215Coremem_S3 sel lower p).mp selected).2 with cycle | partner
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
            (q1215Core_q1215_not_S1_meets_upper_middle sel lower
              (q1215Core_q1215_S3_lower_physical_lt sel lower p selected) q qCross qNotS1)
        · exact ⟨b, bJ, bLine⟩
      have pCross := definition1212LineSet_subset data R sel.layerBelow sel.layerOne sel.thinIndex
        (q1215CoreS2_subset_lineSet sel lower (q1215CoreS3_subset_S2 sel lower selected))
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


end Prop1215SelectedYBondCounted

section Prop1215SelectedGoodBondFamily

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

theorem q1215Core_q1215_actual_S3_good_original_bond
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : q1215ThinUpper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (forestLower : M.IsForestIn hbond (R.atomsAtThin lower))
    (p : M.Line) (selected : p ∈ q1215CoreS3 sel lower) :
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
    have aY := q1215Core_q1213_actual_Y_captures_S3 sel cap lower p selected a aMiddle aLine
    obtain ⟨c, e, parent, child, attached, counted⟩ := q1215Core_q1215_actual_S3_Y_crossing_counted
      path empty ordered sel lower forestLower p selected ⟨a, aBand⟩ aY aLine
    exact ⟨e, Finset.mem_union_right _ parent, M.componentOfClass_subset _ c child,
      attached, c, child, counted⟩
  · have selectedS2 := q1215CoreS3_subset_S2 sel lower selected
    have pSelected := q1215CoreS2_subset_lineSet sel lower selectedS2
    have meetsUpper : M.LineIntersectsAtomSet (R.atomsAtThin sel.zetaU) p := (Finset.mem_filter.mp pSelected).2
    have meetsBand : M.LineIntersectsAtomSet (R.atomsThinIcc lower sel.zetaZero) p := by
      have candidate := ((q1215Coremem_connectedSet sel lower p).mp ((q1215Coremem_S2 sel lower p).mp selectedS2).1).2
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
      q1215Core_q1215_actual_S3_upper_crossing_counted path empty ordered sel lower forestLower p selected c e
        owner parentUpper child⟩

theorem q1215Core_q1215_actual_S3_good_bond_embedding
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : q1215ThinUpper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (forestLower : M.IsForestIn hbond (R.atomsAtThin lower)) :
    let Y := proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
    ∃ bonds : {p : M.Line // p ∈ q1215CoreS3 sel lower} ↪ M.BondEdge,
      ∀ p, hbond.parentAtom (bonds p) ∈ R.atomsAtThin sel.zetaU ∪ Y ∧
        hbond.childAtom (bonds p) ∈ R.atomsAtThin lower ∧ tc15AttachedTo M hbond Y (bonds p) p.val ∧
        ∃ c : M.BondComponent (R.atomsAtThin lower),
          hbond.childAtom (bonds p) ∈ M.componentOfClass (R.atomsAtThin lower) c ∧
          2 ≤ (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
            (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU)).card := by
  intro Y
  let S := q1215CoreS3 sel lower
  have existsBond (p : {p : M.Line // p ∈ S}) :=
    q1215Core_q1215_actual_S3_good_original_bond path empty ordered cap sel lower forestLower p.val p.property
  let choose : {p : M.Line // p ∈ S} → M.BondEdge := fun p => (existsBond p).choose
  have spec (p : {p : M.Line // p ∈ S}) := (existsBond p).choose_spec
  have lineSubset : S ⊆ data.linesCrossingAt sel.layerBelow := fun _ member =>
    definition1212LineSet_subset data R sel.layerBelow sel.layerOne sel.thinIndex
      (q1215CoreS2_subset_lineSet sel lower (q1215CoreS3_subset_S2 sel lower member))
  have unique := q1213_actual_Y_meets_unique_line R hbond (data.linesCrossingAt sel.layerBelow)
    sel.lineSet S lineSubset (some lower) sel.zetaU
  have injective : Function.Injective choose := by
    intro p q same
    have pAttach : tc15AttachedTo M hbond Y (choose p) p.val := (spec p).2.2.1
    have qAttach : tc15AttachedTo M hbond Y (choose p) q.val := same ▸ (spec q).2.2.1
    exact Subtype.ext (tc15_line_eq_of_attachedTo unique p.property q.property pAttach qAttach)
  exact ⟨⟨choose, injective⟩, spec⟩


end Prop1215SelectedGoodBondFamily

section Prop1215ActualSelectedLines

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

theorem q1215Core_q1215_actual_selected_lines_source
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : q1215ThinChoice data hbond R gamma K) (constants : C1215Constants data.bounds gamma K)
    (lower : ThinLayer data.bounds) (chosen : sel.zetaD = some lower) :
    let Y := proposition1213Y R hbond (data.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet (some lower) sel.upper.zetaU
    let S := q1215CoreS3 sel.upper lower
    (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (S.card : ℝ) ∧
      tc15YComponentClosed M R lower sel.upper.zetaU Y ∧
      tc15YMeetsUniqueLine M Y S ∧ tc15YCapturesLine M R lower sel.upper.zetaU Y S := by
  intro Y S
  have convex : M.r105LineConvex (R.atomsThinIcc lower sel.upper.zetaZero) := by
    apply q1213_actual_thin_line_convex R path empty ordered _
      (fun z => lower.Le z ∧ z.Le sel.upper.zetaZero)
    · exact fun a => R.mem_atomsThinIcc lower sel.upper.zetaZero a
    · intro z x u zLower uUpper zx xu
      exact ⟨ThinLayer.le_trans zLower.1 zx, ThinLayer.le_trans xu uUpper.2⟩
  have subset : S ⊆ data.linesCrossingAt sel.upper.layerBelow := fun p member =>
    definition1212LineSet_subset data R sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex
      (q1215CoreS2_subset_lineSet sel.upper lower (q1215CoreS3_subset_S2 sel.upper lower member))
  refine ⟨q1215Corecard_S3_ge sel constants chosen (M.r105Remark105i path convex), ?_, ?_, ?_⟩
  · exact q1213_actual_Y_component_closed R hbond (data.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet (some lower) sel.upper.zetaU
  · exact q1213_actual_Y_meets_unique_line R hbond (data.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet S subset (some lower) sel.upper.zetaU
  · exact q1215Core_q1213_actual_Y_captures_S3 sel.upper cap lower


end Prop1215ActualSelectedLines

end Boltzmann.HardSphere
