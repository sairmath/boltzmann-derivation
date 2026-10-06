module

public import Boltzmann.Molecule.ActualNestedConsumedMask

/-!
# Actual consumed-mask union for either child of the first cut

The actual sidewise atom/port and ordered branch presentations are retained.
On each untouched parent class, all original segment atoms have the SAME
actual child-side status. Thus child affectedness and consumption agree with
the decoded original selection. Parent-consumed coordinates are retained by
the union, not reinterpreted as a new independent chain.

This is the genuine original-class saturation step for either child, not the
already-proved Boolean tree-mask algebra or a singular-source identity.
The seven reused geometric helpers are existing proved declarations whose
visibility ROOT will expose without changing their proof bodies.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBothChildConsumedUnion

open Classical ActualMaskedBranchRemainder ActualNestedConsumedMask
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors

noncomputable section

private theorem uniformly_side {M : RawIncidence} (hp : M.LinePathWellFormed)
    (selection : Finset M.Atom) (edge : M.Edge) (side : Bool)
    (unaffected : ¬ OriginalClassAffected hp selection (M.maximalOvSegmentOf edge))
    (witness : ∃ atom ∈ M.segmentAtoms edge, decide (atom ∈ selection) = side) :
    ∀ atom ∈ M.segmentAtoms edge, decide (atom ∈ selection) = side := by
  obtain ⟨chosen, chosenIncident, chosenSide⟩ := witness
  intro atom incident
  by_cases chosenSelected : chosen ∈ selection
  · have selected : atom ∈ selection := by
      by_contra outside
      exact unaffected ((affected_iff hp selection edge).mpr
        ⟨⟨chosen, chosenIncident, chosenSelected⟩, ⟨atom, incident, outside⟩⟩)
    simpa [chosenSelected, selected] using chosenSide
  · have outside : atom ∉ selection := by
      intro selected
      exact unaffected ((affected_iff hp selection edge).mpr
        ⟨⟨atom, incident, selected⟩, ⟨chosen, chosenIncident, chosenSelected⟩⟩)
    simpa [chosenSelected, outside] using chosenSide

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)

private abbrev childData := generalCutOutputData data wf selection side
private abbrev childName (atom : (childData data wf selection side).incidence.Atom) : data.incidence.Atom :=
  (generalCutOutputAtomEquiv data wf selection side atom).val
private abbrev childPresentation (p : data.incidence.Definition73AtomBranchPresentationFamily) :=
  generalCutOutputBranchPresentationFamily data wf selection side
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection p)

private theorem childName_injective : Function.Injective (childName data wf selection side) := by
  intro first second same
  exact (generalCutOutputAtomEquiv data wf selection side).injective (Subtype.ext same)

private theorem childName_side (atom : (childData data wf selection side).incidence.Atom) :
    decide (childName data wf selection side atom ∈ selection) = side :=
  (generalCutOutputAtomEquiv data wf selection side atom).property

private theorem image_selected (childSelection : Finset (childData data wf selection side).incidence.Atom)
    (atom : (childData data wf selection side).incidence.Atom) :
    childName data wf selection side atom ∈ childSelection.image (childName data wf selection side) ↔
      atom ∈ childSelection := by
  exact Finset.mem_image.trans ⟨fun ⟨other, chosen, same⟩ =>
    (childName_injective data wf selection side same) ▸ chosen,
    fun chosen => ⟨atom, chosen, rfl⟩⟩

private theorem child_branch_readers (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (c : (childData data wf selection side).incidence.Atom × Bool) :
    let r := generalCutOutputRealization data wf selection side
    (r.edgeEquiv.symm (branchBottomEdge (childPresentation data wf selection side p) c)).val =
        (generalCutData data wf selection).incidence.portEdge
          (if c.2 then (p (childName data wf selection side c.1)).bottomSecond
           else (p (childName data wf selection side c.1)).bottomFirst) ∧
      (r.edgeEquiv.symm (branchTopEdge (childPresentation data wf selection side p) c)).val =
        (generalCutData data wf selection).incidence.portEdge
          (if c.2 then (p (childName data wf selection side c.1)).topSecond
           else (p (childName data wf selection side c.1)).topFirst) := by
  rcases c with ⟨atom, branch⟩
  cases branch <;> exact restriction_branch_edges (generalCutOutputRealization data wf selection side)
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection p) _

private theorem child_branch_forms (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (c : (childData data wf selection side).incidence.Atom × Bool) :
    let old := (childName data wf selection side c.1, c.2)
    let target := (childData data wf selection side).incidence
    let q := childPresentation data wf selection side p
    (target.edgeForm (branchBottomEdge q c) = .bond →
        data.incidence.edgeForm (branchBottomEdge p old) = .bond) ∧
      (target.edgeForm (branchTopEdge q c) = .bond →
        data.incidence.edgeForm (branchTopEdge p old) = .bond) := by
  dsimp only
  let r := generalCutOutputRealization data wf selection side
  have reflect (port : data.incidence.Port) (edge : (childData data wf selection side).incidence.Edge)
      (reader : (r.edgeEquiv.symm edge).val = (generalCutData data wf selection).incidence.portEdge port)
      (bond : (childData data wf selection side).incidence.edgeForm edge = .bond) :
      data.incidence.edgeForm (data.incidence.portEdge port) = .bond := by
    by_contra nonbond
    have form := r.edgeForm_map (r.edgeEquiv.symm edge)
    rw [Equiv.apply_symm_apply, bond, reader] at form
    have inherited := generalCutRaw_inherited_portForm wf.linePathWellFormed
      wf.parentAcyclic selection port nonbond
    exact nonbond (inherited.symm.trans form.symm)
  rcases c with ⟨atom, branch⟩
  cases branch <;> exact ⟨reflect _ _ (child_branch_readers data wf selection side p _).1,
    reflect _ _ (child_branch_readers data wf selection side p _).2⟩

private theorem child_branch_forms_of_unaffected
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (c : (childData data wf selection side).incidence.Atom × Bool)
    (kind : data.incidence.atomKind (childName data wf selection side c.1) = .O)
    (unaffected : ¬ OriginalClassAffected wf.linePathWellFormed selection
      (data.incidence.maximalOvSegmentOf (branchBottomEdge p (childName data wf selection side c.1, c.2)))) :
    let target := (childData data wf selection side).incidence
    let q := childPresentation data wf selection side p
    target.edgeForm (branchBottomEdge q c) =
        data.incidence.edgeForm (branchBottomEdge p (childName data wf selection side c.1, c.2)) ∧
      target.edgeForm (branchTopEdge q c) =
        data.incidence.edgeForm (branchTopEdge p (childName data wf selection side c.1, c.2)) := by
  dsimp only
  let r := generalCutOutputRealization data wf selection side
  have upperUnaffected := unaffected_of_same wf.linePathWellFormed selection
    (data.incidence.sameMaximalOvSegment_of_oSerialNext
      ⟨_, kind, branch_serial p (childName data wf selection side c.1, c.2)⟩) unaffected
  have form (port : data.incidence.Port) (edge : (childData data wf selection side).incidence.Edge)
      (reader : (r.edgeEquiv.symm edge).val = (generalCutData data wf selection).incidence.portEdge port)
      (noClass : ¬ OriginalClassAffected wf.linePathWellFormed selection
        (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port))) :
      (childData data wf selection side).incidence.edgeForm edge =
        data.incidence.edgeForm (data.incidence.portEdge port) := by
    have untouched : ¬ OriginalPortAffected wf.linePathWellFormed selection port := fun h => noClass h.2
    have mapping := r.edgeForm_map (r.edgeEquiv.symm edge)
    rw [Equiv.apply_symm_apply, reader] at mapping
    change _ = (generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).edgeForm
      ((generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).portEdge port) at mapping
    rw [generalCutRaw_portEdge_untouched wf.linePathWellFormed wf.parentAcyclic selection port untouched,
      generalCutRaw_untouched_edgeForm] at mapping
    exact mapping
  rcases c with ⟨atom, branch⟩
  cases branch <;> exact ⟨form _ _ (child_branch_readers data wf selection side p _).1 unaffected,
    form _ _ (child_branch_readers data wf selection side p _).2 upperUnaffected⟩

private theorem child_segmentAtoms (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (c : (childData data wf selection side).incidence.Atom × Bool)
    (unaffected : ¬ OriginalClassAffected wf.linePathWellFormed selection
      (data.incidence.maximalOvSegmentOf (branchBottomEdge p (childName data wf selection side c.1, c.2))))
    (atom : (childData data wf selection side).incidence.Atom) :
    atom ∈ (childData data wf selection side).incidence.segmentAtoms
        (branchBottomEdge (childPresentation data wf selection side p) c) ↔
      childName data wf selection side atom ∈ data.incidence.segmentAtoms
        (branchBottomEdge p (childName data wf selection side c.1, c.2)) := by
  let r := generalCutOutputRealization data wf selection side
  let port : data.incidence.Port :=
    if c.2 then (p (childName data wf selection side c.1)).bottomSecond
    else (p (childName data wf selection side c.1)).bottomFirst
  have portEq : data.incidence.portEdge port =
      branchBottomEdge p (childName data wf selection side c.1, c.2) := by
    dsimp only [port]
    cases c.2 <;> rfl
  have reader : (r.edgeEquiv.symm
      (branchBottomEdge (childPresentation data wf selection side p) c)).val =
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).portEdge port :=
    (child_branch_readers data wf selection side p c).1
  have originalClass := cut_segmentAtoms wf.linePathWellFormed wf.parentAcyclic selection port
    (by rw [portEq]; exact unaffected)
  have classTransport : (generalCutData data wf selection).incidence.segmentAtoms
      (r.edgeEquiv.symm (branchBottomEdge (childPresentation data wf selection side p) c)).val =
      data.incidence.segmentAtoms (branchBottomEdge p (childName data wf selection side c.1, c.2)) := by
    change (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).segmentAtoms _ = _
    rw [reader]
    exact originalClass.trans (congrArg data.incidence.segmentAtoms portEq)
  have restricted := restriction_segmentAtoms r
    (branchBottomEdge (childPresentation data wf selection side p) c) atom
  rw [classTransport] at restricted
  exact restricted

/-- On an untouched parent class, actual child affectedness is exactly original decoded affectedness. -/
theorem child_affected_iff (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (childData data wf selection side).incidence.Atom)
    (c : (childData data wf selection side).incidence.Atom × Bool)
    (unaffected : ¬ OriginalClassAffected wf.linePathWellFormed selection
      (data.incidence.maximalOvSegmentOf (branchBottomEdge p (childName data wf selection side c.1, c.2)))) :
    OriginalClassAffected (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
        childSelection ((childData data wf selection side).incidence.maximalOvSegmentOf
          (branchBottomEdge (childPresentation data wf selection side p) c)) ↔
      OriginalClassAffected wf.linePathWellFormed (childSelection.image (childName data wf selection side))
        (data.incidence.maximalOvSegmentOf (branchBottomEdge p (childName data wf selection side c.1, c.2))) := by
  rw [affected_iff, affected_iff]
  have allSide := uniformly_side wf.linePathWellFormed selection _ side unaffected
    ⟨childName data wf selection side c.1, branch_atoms p _, childName_side data wf selection side c.1⟩
  have witnesses (predicate : data.incidence.Atom → Prop) :
      (∃ atom ∈ (childData data wf selection side).incidence.segmentAtoms
        (branchBottomEdge (childPresentation data wf selection side p) c), predicate (childName data wf selection side atom)) ↔
      ∃ atom ∈ data.incidence.segmentAtoms
        (branchBottomEdge p (childName data wf selection side c.1, c.2)), predicate atom := by
    constructor
    · rintro ⟨atom, incident, value⟩
      exact ⟨_, (child_segmentAtoms data wf selection side p c unaffected atom).mp incident, value⟩
    · rintro ⟨atom, incident, value⟩
      let named := (generalCutOutputAtomEquiv data wf selection side).symm
        ⟨atom, allSide atom incident⟩
      have decoded : childName data wf selection side named = atom :=
        congrArg Subtype.val ((generalCutOutputAtomEquiv data wf selection side).apply_symm_apply _)
      exact ⟨named, (child_segmentAtoms data wf selection side p c unaffected named).mpr
        (by rw [decoded]; exact incident), by rw [decoded]; exact value⟩
  have selected := witnesses (fun atom => atom ∈ childSelection.image (childName data wf selection side))
  have unselected := witnesses (fun atom => atom ∉ childSelection.image (childName data wf selection side))
  simp only [image_selected data wf selection side childSelection] at selected unselected
  exact and_congr selected unselected

private theorem child_mask_off_parent (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (childData data wf selection side).incidence.Atom)
    (c : (childData data wf selection side).incidence.Atom × Bool)
    (outside : (childName data wf selection side c.1, c.2) ∉
      actualConsumedMask wf.linePathWellFormed p selection) :
    c ∈ actualConsumedMask (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
        (childPresentation data wf selection side p) childSelection ↔
      (childName data wf selection side c.1, c.2) ∈ actualConsumedMask wf.linePathWellFormed p
        (childSelection.image (childName data wf selection side)) := by
  let childWF := generalCutOutputData_wellFormed data wf selection side
  have kindRead := generalCutOutput_atomKind data wf selection side c.1
  have noClass
      (kind : data.incidence.atomKind (childName data wf selection side c.1) = .O)
      (bottom : data.incidence.edgeForm (branchBottomEdge p (childName data wf selection side c.1, c.2)) = .bond)
      (top : data.incidence.edgeForm (branchTopEdge p (childName data wf selection side c.1, c.2)) = .bond) :
      ¬ OriginalClassAffected wf.linePathWellFormed selection
        (data.incidence.maximalOvSegmentOf (branchBottomEdge p (childName data wf selection side c.1, c.2))) := by
    intro affected
    exact outside ((mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic p selection _).mpr
      ⟨kind, bottom, top, affected⟩)
  rw [mem_actualConsumedMask_iff childWF.linePathWellFormed childWF.parentAcyclic,
    mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic]
  constructor
  · rintro ⟨kind, bottom, top, affected⟩
    have originalKind : data.incidence.atomKind (childName data wf selection side c.1) = .O :=
      kindRead.symm.trans kind
    have originalBottom := (child_branch_forms data wf selection side p c).1 bottom
    have originalTop := (child_branch_forms data wf selection side p c).2 top
    exact ⟨originalKind, originalBottom, originalTop,
      (child_affected_iff data wf selection side p childSelection c
        (noClass originalKind originalBottom originalTop)).mp affected⟩
  · rintro ⟨kind, bottom, top, affected⟩
    have unaffected := noClass kind bottom top
    have forms := child_branch_forms_of_unaffected data wf selection side p c kind unaffected
    exact ⟨kindRead.trans kind, forms.1.trans bottom, forms.2.trans top,
      (child_affected_iff data wf selection side p childSelection c unaffected).mpr affected⟩

/-- A second cut of EITHER actual child consumes, outside the first
mask, exactly the original coordinates consumed by its literal original
atom selection. Parent-affected classes are absorbed by the first mask;
untouched classes are transported by their real ports and maximal paths.
There is no class-alignment, mask-alignment, or source-law premise. -/
theorem actual_both_child_consumedMask_union
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (generalCutOutputData data wf selection side).incidence.Atom) :
    let childName := fun atom => (generalCutOutputAtomEquiv data wf selection side atom).val
    let childPresentations := generalCutOutputBranchPresentationFamily data wf selection side
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection presentations)
    let parentMask := actualConsumedMask wf.linePathWellFormed presentations selection
    parentMask ∪ (actualConsumedMask
        (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
        childPresentations childSelection).image (fun coordinate => (childName coordinate.1, coordinate.2)) =
      parentMask ∪ actualConsumedMask wf.linePathWellFormed presentations (childSelection.image childName) := by
  dsimp only
  ext coordinate
  constructor
  · intro unionMember
    rcases Finset.mem_union.mp unionMember with parentMember | liftedMember
    · exact Finset.mem_union_left _ parentMember
    · by_cases parentMember : coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations selection
      · exact Finset.mem_union_left _ parentMember
      · obtain ⟨childCoordinate, childMember, same⟩ := Finset.mem_image.mp liftedMember
        have outside : (childName data wf selection side childCoordinate.1, childCoordinate.2) ∉
            actualConsumedMask wf.linePathWellFormed presentations selection := by
          rw [same]
          exact parentMember
        have originalMember := (child_mask_off_parent data wf selection side presentations childSelection
          childCoordinate outside).mp childMember
        exact Finset.mem_union_right _ (by rw [← same]; exact originalMember)
  · intro unionMember
    rcases Finset.mem_union.mp unionMember with parentMember | originalMember
    · exact Finset.mem_union_left _ parentMember
    · by_cases parentMember : coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations selection
      · exact Finset.mem_union_left _ parentMember
      · have facts := (mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic presentations
          (childSelection.image (childName data wf selection side)) coordinate).mp originalMember
        have unaffected : ¬ OriginalClassAffected wf.linePathWellFormed selection
            (data.incidence.maximalOvSegmentOf (branchBottomEdge presentations coordinate)) := by
          intro affected
          exact parentMember ((mem_actualConsumedMask_iff wf.linePathWellFormed wf.parentAcyclic
            presentations selection coordinate).mpr ⟨facts.1, facts.2.1, facts.2.2.1, affected⟩)
        obtain ⟨selectedAtom, incident, chosen⟩ :=
          ((affected_iff wf.linePathWellFormed _ _).mp facts.2.2.2).1
        have selectedSide : decide (selectedAtom ∈ selection) = side := by
          obtain ⟨childAtom, _childMember, decoded⟩ := Finset.mem_image.mp chosen
          rw [← decoded]
          exact childName_side data wf selection side childAtom
        have coordinateSide := uniformly_side wf.linePathWellFormed selection _ side unaffected
          ⟨selectedAtom, incident, selectedSide⟩ coordinate.1 (branch_atoms presentations coordinate)
        let childAtom := (generalCutOutputAtomEquiv data wf selection side).symm
          ⟨coordinate.1, coordinateSide⟩
        have decoded : childName data wf selection side childAtom = coordinate.1 :=
          congrArg Subtype.val ((generalCutOutputAtomEquiv data wf selection side).apply_symm_apply _)
        have same : (childName data wf selection side childAtom, coordinate.2) = coordinate :=
          Prod.ext decoded rfl
        have outside : (childName data wf selection side childAtom, coordinate.2) ∉
            actualConsumedMask wf.linePathWellFormed presentations selection := by
          rw [same]
          exact parentMember
        have childMember := (child_mask_off_parent data wf selection side presentations childSelection
          (childAtom, coordinate.2) outside).mpr (by rw [same]; exact originalMember)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(childAtom, coordinate.2), childMember, same⟩)

end

end Boltzmann.Molecule.ActualBothChildConsumedUnion
