module

public import Boltzmann.Molecule.Cutting.Prop1213YComponents

/-!
# Actual Y lies below the selected physical upper layer

The selected line avoids all earlier thin indices in the selected physical
upper layer. Every selected Y component meets that line and only that line
among the physical crossing lines. If the component entered the upper
physical layer, its first crossing bond would have to belong to the same
selected line, contradicting its avoidance. Hence every Y-to-upper bond
crosses the original physical boundary and belongs to its crossing set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

private theorem middle_info (lower : Option (ThinLayer data.bounds))
    (upper : ThinLayer data.bounds) {a : M.Atom}
    (member : a ∈ layerSelectionMiddle R lower upper) :
    a ∉ R.deleted ∧ (R.thinLayer a).Lt upper := by
  cases lower with
  | none => exact (R.mem_atomsThinIio upper a).mp member
  | some lower =>
      have info := (R.mem_atomsThinIoo lower upper a).mp member
      exact ⟨info.1, info.2.2⟩

private theorem selected_line_below
    (sel : Definition1212Upper data hbond R gamma K)
    (lower : Option (ThinLayer data.bounds)) {p : M.Line} (pSelected : p ∈ sel.lineSet)
    {a : M.Atom} (inside : a ∈ layerSelectionMiddle R lower sel.zetaU)
    (onLine : M.AtomOnLine a p) : (data.atomLayer a).val < sel.layerOne.val := by
  have info := middle_info lower sel.zetaU inside
  have thinLt : (data.atomLayer a).val < sel.layerOne.val ∨
      (data.atomLayer a).val = sel.layerOne.val ∧ R.index a < sel.thinIndex := info.2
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
  exact avoided (R.index a) indexLt ⟨a, atThin, onLine⟩

private theorem line_crosses_boundary
    (span : data.AtomsWithinLifespans) (below upper : AtomLayer data.bounds)
    (adjacent : below.val + 1 = upper.val) {p : M.Line} {a b : M.Atom}
    (aLine : M.AtomOnLine a p) (bLine : M.AtomOnLine b p)
    (aBelow : (data.atomLayer a).val < upper.val)
    (bAbove : upper.val ≤ (data.atomLayer b).val) : p ∈ data.linesCrossingAt below := by
  apply (data.mem_linesCrossingAt below p).mpr
  apply (data.lineCrossesAt_iff_endpointIndex p below).mpr
  have lo := (span aLine).1
  have hi := (span bLine).2
  rw [FinishLayer.contains_iff_le_endpointIndex] at hi
  constructor <;> omega

/-- Definition 12.13's actual Y lies strictly below Definition 12.12's
selected upper physical layer. This uses the original line lifespans and
selection avoidance, with no Y physical-location certificate. -/
theorem q1213_actual_Y_below_physical_upper
    (span : data.AtomsWithinLifespans)
    (sel : Definition1212Upper data hbond R gamma K)
    (lower : Option (ThinLayer data.bounds)) :
    ∀ a ∈ proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet lower sel.zetaU,
      (data.atomLayer a).val < sel.layerOne.val := by
  intro atom member
  let middle := layerSelectionMiddle R lower sel.zetaU
  obtain ⟨c, selected, componentEq⟩ := q1213_actual_Y_component_selected R hbond
    (data.linesCrossingAt sel.layerBelow) sel.lineSet lower sel.zetaU ⟨atom, member⟩
  let component := M.componentOfClass middle c
  have atomComp : atom ∈ component := by
    change atom ∈ M.componentOfClass (layerSelectionMiddle R lower sel.zetaU) c
    rw [← componentEq]
    exact M.anchor_mem_connectedComponentAtomsAt _ _
  obtain ⟨p, pSelected, onlyLine⟩ := selected.1
  have pCross : p ∈ (data.linesCrossingAt sel.layerBelow).filter (fun q => M.LineIntersectsAtomSet component q) := by
    rw [onlyLine]
    exact Finset.mem_singleton_self p
  obtain ⟨a, aComp, aLine⟩ := (Finset.mem_filter.mp pCross).2
  have aBelow := selected_line_below sel lower pSelected (M.componentOfClass_subset middle c aComp) aLine
  let low := component.filter (fun x => (data.atomLayer x).val < sel.layerOne.val)
  have closed : ∀ x ∈ low, ∀ y ∈ middle, M.BondAdjacent x y → y ∈ low := by
    intro x xLow y yMiddle edge
    obtain ⟨xComp, xBelow⟩ := Finset.mem_filter.mp xLow
    obtain ⟨xMiddle, xClass⟩ := (M.mem_componentOfClass middle c x).mp xComp
    have yComp : y ∈ component := (M.mem_componentOfClass middle c y).mpr ⟨yMiddle,
      ((M.bondComponentMk_eq_iff middle ⟨y, yMiddle⟩ ⟨x, xMiddle⟩).mpr
        (Relation.EqvGen.rel _ _ (M.bondAdjacent_symm edge))).trans xClass⟩
    refine Finset.mem_filter.mpr ⟨yComp, ?_⟩
    by_contra notBelow
    have crossing (q : M.Line) (xLine : M.AtomOnLine x q) (yLine : M.AtomOnLine y q) : False := by
      have qCross := line_crosses_boundary span sel.layerBelow sel.layerOne sel.layerBelow_succ
        xLine yLine xBelow (by omega)
      have qOnly : q ∈ (data.linesCrossingAt sel.layerBelow).filter (fun r => M.LineIntersectsAtomSet component r) :=
        Finset.mem_filter.mpr ⟨qCross, ⟨y, yComp, yLine⟩⟩
      rw [onlyLine, Finset.mem_singleton] at qOnly
      rw [qOnly] at yLine
      exact notBelow (selected_line_below sel lower pSelected yMiddle yLine)
    rcases edge with ⟨e, via⟩ | ⟨e, via⟩
    · exact crossing (M.lineOfEdge e) (M.parentVia_atomsOnLine via).1 (M.parentVia_atomsOnLine via).2
    · exact crossing (M.lineOfEdge e) (M.parentVia_atomsOnLine via).2 (M.parentVia_atomsOnLine via).1
  obtain ⟨aMiddle, aClass⟩ := (M.mem_componentOfClass middle c a).mp aComp
  obtain ⟨atomMiddle, atomClass⟩ := (M.mem_componentOfClass middle c atom).mp atomComp
  have connected := (M.bondComponentMk_eq_iff middle ⟨a, aMiddle⟩ ⟨atom, atomMiddle⟩).mp
    (aClass.trans atomClass.symm)
  exact (Finset.mem_filter.mp ((M.opt1_mem_of_sameBondComponent closed connected).mp
    (Finset.mem_filter.mpr ⟨aComp, aBelow⟩))).2

/-- Every original bond joining the actual selected Y to the upper thin
layer belongs to the original physical crossing set used to select Y. -/
theorem q1213_actual_Y_upper_bond_crossing_line
    (span : data.AtomsWithinLifespans)
    (sel : Definition1212Upper data hbond R gamma K)
    (lower : Option (ThinLayer data.bounds)) (e : M.BondEdge)
    (member : e ∈ M.udBondsBetween hbond
      (proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet lower sel.zetaU)
      (R.atomsAtThin sel.zetaU)) : M.lineOfEdge e.val ∈ data.linesCrossingAt sel.layerBelow := by
  have lines := M.parentVia_atomsOnLine (hbond.parentVia_endpoints e)
  have upperLayer {a : M.Atom} (inside : a ∈ R.atomsAtThin sel.zetaU) :
      sel.layerOne.val ≤ (data.atomLayer a).val := by
    have eq := congrArg (fun z => z.layer.val) ((R.mem_atomsAtThin sel.zetaU a).mp inside).2
    exact le_of_eq eq.symm
  rcases (M.ud_mem_udBondsBetween hbond _ _ e).mp member with ⟨parent, child⟩ | ⟨parent, child⟩
  · exact line_crosses_boundary span sel.layerBelow sel.layerOne sel.layerBelow_succ lines.1 lines.2
      (q1213_actual_Y_below_physical_upper span sel lower _ parent) (upperLayer child)
  · exact line_crosses_boundary span sel.layerBelow sel.layerOne sel.layerBelow_succ lines.2 lines.1
      (q1213_actual_Y_below_physical_upper span sel lower _ child) (upperLayer parent)

end Boltzmann.Molecule.RawIncidence
