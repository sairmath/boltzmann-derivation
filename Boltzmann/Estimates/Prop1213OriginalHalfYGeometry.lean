module

public import Boltzmann.Estimates.Prop1213OriginalHalfUpper
public import Boltzmann.Molecule.Cutting.Prop1213YUniqueAttachment
public import Boltzmann.Molecule.Cutting.Prop1213YForest

/-!
# Original boundary selection supplies Y's physical position

Prove the source geometry directly from the actual selected-line
avoidance. The H0 branch is the true first physical layer and its Y is
empty; positive boundaries use the unchanged component crossing proof.
No old positive-only selector or physical-location certificate is built.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : LabeledMolecule} {R : M.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

private theorem middle_info (lower : Option (ThinLayer M.data.layers.bounds))
    (upper : ThinLayer M.data.layers.bounds) {a : M.data.incidence.Atom}
    (member : a ∈ layerSelectionMiddle R lower upper) :
    a ∉ R.deleted ∧ (R.thinLayer a).Lt upper := by
  cases lower with
  | none => exact (R.mem_atomsThinIio upper a).mp member
  | some lower =>
      have info := (R.mem_atomsThinIoo lower upper a).mp member
      exact ⟨info.1, info.2.2⟩

private theorem selected_line_below
    (sel : q1213OriginalHalfUpper M R gamma K)
    (lower : Option (ThinLayer M.data.layers.bounds)) {p : M.data.incidence.Line} (pSelected : p ∈ sel.lineSet)
    {a : M.data.incidence.Atom} (inside : a ∈ layerSelectionMiddle R lower sel.zetaU)
    (onLine : M.data.incidence.AtomOnLine a p) : (M.data.layers.atomLayer a).val < sel.layerOne.val := by
  have info := middle_info lower sel.zetaU inside
  have thinLt : (M.data.layers.atomLayer a).val < sel.layerOne.val ∨
      (M.data.layers.atomLayer a).val = sel.layerOne.val ∧ R.index a < sel.thinIndex := info.2
  by_contra absent
  have layerEq : M.data.layers.atomLayer a = sel.layerOne := Subtype.ext (by omega)
  have indexLt : R.index a < sel.thinIndex := by omega
  have atThin : a ∈ R.atomsAtThin (ThinLayer.mk sel.layerOne (R.index a)) := by
    apply (R.mem_atomsAtThin _ a).mpr
    refine ⟨info.1, ?_⟩
    change ThinLayer.mk (M.data.layers.atomLayer a) (R.index a) = _
    rw [layerEq]
  have avoided : ∀ k < sel.thinIndex,
      ¬ M.data.incidence.LineIntersectsAtomSet (R.atomsAtThin (ThinLayer.mk sel.layerOne k)) p :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp pSelected).1).2
  exact avoided (R.index a) indexLt ⟨a, atThin, onLine⟩

private theorem line_crosses_boundary
    (span : M.data.layers.AtomsWithinLifespans) (below upper : AtomLayer M.data.layers.bounds)
    (adjacent : below.val + 1 = upper.val) {p : M.data.incidence.Line} {a b : M.data.incidence.Atom}
    (aLine : M.data.incidence.AtomOnLine a p) (bLine : M.data.incidence.AtomOnLine b p)
    (aBelow : (M.data.layers.atomLayer a).val < upper.val)
    (bAbove : upper.val ≤ (M.data.layers.atomLayer b).val) : p ∈ M.data.layers.linesCrossingAt below := by
  apply (M.data.layers.mem_linesCrossingAt below p).mpr
  apply (M.data.layers.lineCrossesAt_iff_endpointIndex p below).mpr
  have lo := (span aLine).1
  have hi := (span bLine).2
  rw [FinishLayer.contains_iff_le_endpointIndex] at hi
  constructor <;> omega

/-- Definition 12.13's actual Y lies strictly below Definition 12.12's
selected upper physical layer. This uses the original line lifespans and
selection avoidance, with no Y physical-location certificate. -/
private theorem positive_Y_below
    (span : M.data.layers.AtomsWithinLifespans)
    (sel : q1213OriginalHalfUpper M R gamma K)
    (below : AtomLayer M.data.layers.bounds) (boundary : sel.boundary = some below)
    (lower : Option (ThinLayer M.data.layers.bounds)) :
    ∀ a ∈ proposition1213Y R M.wellFormed.bondOrientation (M.data.layers.linesCrossingAt below) sel.lineSet lower sel.zetaU,
      (M.data.layers.atomLayer a).val < sel.layerOne.val := by
  have adjacent : below.val + 1 = sel.layerOne.val := by
    have same := sel.adjacent
    rw [boundary] at same
    exact same
  intro atom member
  let middle := layerSelectionMiddle R lower sel.zetaU
  obtain ⟨c, selected, componentEq⟩ := q1213_actual_Y_component_selected R M.wellFormed.bondOrientation
    (M.data.layers.linesCrossingAt below) sel.lineSet lower sel.zetaU ⟨atom, member⟩
  let component := M.data.incidence.componentOfClass middle c
  have atomComp : atom ∈ component := by
    change atom ∈ M.data.incidence.componentOfClass (layerSelectionMiddle R lower sel.zetaU) c
    rw [← componentEq]
    exact M.data.incidence.anchor_mem_connectedComponentAtomsAt _ _
  obtain ⟨p, pSelected, onlyLine⟩ := selected.1
  have pCross : p ∈ (M.data.layers.linesCrossingAt below).filter (fun q => M.data.incidence.LineIntersectsAtomSet component q) := by
    rw [onlyLine]
    exact Finset.mem_singleton_self p
  obtain ⟨a, aComp, aLine⟩ := (Finset.mem_filter.mp pCross).2
  have aBelow := selected_line_below sel lower pSelected (M.data.incidence.componentOfClass_subset middle c aComp) aLine
  let low := component.filter (fun x => (M.data.layers.atomLayer x).val < sel.layerOne.val)
  have closed : ∀ x ∈ low, ∀ y ∈ middle, M.data.incidence.BondAdjacent x y → y ∈ low := by
    intro x xLow y yMiddle edge
    obtain ⟨xComp, xBelow⟩ := Finset.mem_filter.mp xLow
    obtain ⟨xMiddle, xClass⟩ := (M.data.incidence.mem_componentOfClass middle c x).mp xComp
    have yComp : y ∈ component := (M.data.incidence.mem_componentOfClass middle c y).mpr ⟨yMiddle,
      ((M.data.incidence.bondComponentMk_eq_iff middle ⟨y, yMiddle⟩ ⟨x, xMiddle⟩).mpr
        (Relation.EqvGen.rel _ _ (M.data.incidence.bondAdjacent_symm edge))).trans xClass⟩
    refine Finset.mem_filter.mpr ⟨yComp, ?_⟩
    by_contra notBelow
    have crossing (q : M.data.incidence.Line) (xLine : M.data.incidence.AtomOnLine x q) (yLine : M.data.incidence.AtomOnLine y q) : False := by
      have qCross := line_crosses_boundary span below sel.layerOne adjacent
        xLine yLine xBelow (by omega)
      have qOnly : q ∈ (M.data.layers.linesCrossingAt below).filter (fun r => M.data.incidence.LineIntersectsAtomSet component r) :=
        Finset.mem_filter.mpr ⟨qCross, ⟨y, yComp, yLine⟩⟩
      rw [onlyLine, Finset.mem_singleton] at qOnly
      rw [qOnly] at yLine
      exact notBelow (selected_line_below sel lower pSelected yMiddle yLine)
    rcases edge with ⟨e, via⟩ | ⟨e, via⟩
    · exact crossing (M.data.incidence.lineOfEdge e) (M.data.incidence.parentVia_atomsOnLine via).1 (M.data.incidence.parentVia_atomsOnLine via).2
    · exact crossing (M.data.incidence.lineOfEdge e) (M.data.incidence.parentVia_atomsOnLine via).2 (M.data.incidence.parentVia_atomsOnLine via).1
  obtain ⟨aMiddle, aClass⟩ := (M.data.incidence.mem_componentOfClass middle c a).mp aComp
  obtain ⟨atomMiddle, atomClass⟩ := (M.data.incidence.mem_componentOfClass middle c atom).mp atomComp
  have connected := (M.data.incidence.bondComponentMk_eq_iff middle ⟨a, aMiddle⟩ ⟨atom, atomMiddle⟩).mp
    (aClass.trans atomClass.symm)
  exact (Finset.mem_filter.mp ((M.data.incidence.opt1_mem_of_sameBondComponent closed connected).mp
    (Finset.mem_filter.mpr ⟨aComp, aBelow⟩))).2


/-- In the true first physical layer, every selected component would
need a selected line below layer one. Thus literal Y is empty for either
kind of lower interval; the physical lower region itself is unchanged. -/
theorem q1213_half_first_Y_empty (lower : M.data.layers.bounds.ellLo = 1)
    (sel : q1213OriginalHalfUpper M R gamma K) (first : sel.layerOne.val = 1)
    (lowerChoice : Option (ThinLayer M.data.layers.bounds)) :
    proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
      sel.lineSet lowerChoice sel.zetaU = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro atom member
  rw [proposition1213Y, Finset.mem_biUnion] at member
  obtain ⟨component, chosen, _⟩ := member
  obtain ⟨⟨p, selected, onlyLine⟩, _⟩ := (Finset.mem_filter.mp chosen).2
  have meets : p ∈ (q1213BoundaryLines M sel.boundary).filter
      (fun q => M.data.incidence.LineIntersectsAtomSet
        (M.data.incidence.componentOfClass (layerSelectionMiddle R lowerChoice sel.zetaU) component) q) := by
    rw [onlyLine]
    exact Finset.mem_singleton_self p
  obtain ⟨a, aComponent, onLine⟩ := (Finset.mem_filter.mp meets).2
  have physical := selected_line_below sel lowerChoice selected
    (M.data.incidence.componentOfClass_subset _ component aComponent) onLine
  have low := AtomLayer.lower_le (M.data.layers.atomLayer a)
  omega

/-- The actual original-boundary selector places every original Y atom
strictly below its chosen physical upper layer, including H0. -/
theorem q1213_half_Y_below_physical_upper (lower : M.data.layers.bounds.ellLo = 1)
    (sel : q1213OriginalHalfUpper M R gamma K)
    (lowerChoice : Option (ThinLayer M.data.layers.bounds)) :
    ∀ a ∈ proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
      sel.lineSet lowerChoice sel.zetaU, (M.data.layers.atomLayer a).val < sel.layerOne.val := by
  intro a member
  cases boundary : sel.boundary with
  | none =>
      have first : sel.layerOne.val = 1 := by
        have adjacent := sel.adjacent
        rw [boundary] at adjacent
        exact adjacent.symm
      rw [q1213_half_first_Y_empty lower sel first lowerChoice] at member
      exact False.elim (Finset.notMem_empty a member)
  | some below =>
      apply positive_Y_below M.wellFormed.atomsWithinLifespans sel below boundary lowerChoice a
      simpa only [boundary, q1213BoundaryLines] using member

/-- Every actual Y-to-upper bond belongs to the same original boundary
line set used by Y. No crossing-line certificate is supplied. -/
theorem q1213_half_Y_upper_bond_crossing_line (lower : M.data.layers.bounds.ellLo = 1)
    (sel : q1213OriginalHalfUpper M R gamma K)
    (lowerChoice : Option (ThinLayer M.data.layers.bounds)) (e : M.data.incidence.BondEdge)
    (member : e ∈ M.data.incidence.udBondsBetween M.wellFormed.bondOrientation
      (proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
        sel.lineSet lowerChoice sel.zetaU) (R.atomsAtThin sel.zetaU)) :
    M.data.incidence.lineOfEdge e.val ∈ q1213BoundaryLines M sel.boundary := by
  have lines := M.data.incidence.parentVia_atomsOnLine (M.wellFormed.bondOrientation.parentVia_endpoints e)
  have upperLayer {a : M.data.incidence.Atom} (inside : a ∈ R.atomsAtThin sel.zetaU) :
      sel.layerOne.val ≤ (M.data.layers.atomLayer a).val := by
    have equal := congrArg (fun z => z.layer.val) ((R.mem_atomsAtThin sel.zetaU a).mp inside).2
    exact le_of_eq equal.symm
  cases boundary : sel.boundary with
  | none =>
      have first : sel.layerOne.val = 1 := by
        have adjacent := sel.adjacent
        rw [boundary] at adjacent
        exact adjacent.symm
      rw [q1213_half_first_Y_empty lower sel first lowerChoice] at member
      rcases (M.data.incidence.ud_mem_udBondsBetween M.wellFormed.bondOrientation _ _ e).mp member with
        ⟨impossible, _⟩ | ⟨_, impossible⟩ <;> exact False.elim (Finset.notMem_empty _ impossible)
  | some below =>
      have adjacent : below.val + 1 = sel.layerOne.val := by
        have same := sel.adjacent
        rw [boundary] at same
        exact same
      change M.data.incidence.lineOfEdge e.val ∈ M.data.layers.linesCrossingAt below
      rcases (M.data.incidence.ud_mem_udBondsBetween M.wellFormed.bondOrientation _ _ e).mp member with
        ⟨parent, child⟩ | ⟨parent, child⟩
      · exact line_crosses_boundary M.wellFormed.atomsWithinLifespans below sel.layerOne adjacent
          lines.1 lines.2 (q1213_half_Y_below_physical_upper lower sel lowerChoice _ parent) (upperLayer child)
      · exact line_crosses_boundary M.wellFormed.atomsWithinLifespans below sel.layerOne adjacent
          lines.2 lines.1 (q1213_half_Y_below_physical_upper lower sel lowerChoice _ child) (upperLayer parent)

end Boltzmann.HardSphere
