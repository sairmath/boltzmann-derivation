module

public import Boltzmann.Molecule.ActualBothChildNewSource

/-!
# Actual newly affected class families on either output

The target is the actual child affected-class subtype whose decoded original
anchor class is unaffected by the parent. Its inverse is constructed from
real incident ports and the child's selected/unselected witnesses. The
existing per-class ALL-bond equivalence supplies the two inverse laws.
No family alignment or source identity is supplied as an assumption.
This finite carrier step serves the whole SAME-Q source consumer; it is not
itself a contact measure, profile limit or complete operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBothChildClassFamily

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.OriginalVectorChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open ActualCutStarVectorSplit ActualBothChildClassAllocation ActualBothChildNewClass

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection side)).Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "F" => MoleculeData.incidence (generalCutOutputData data wf selection side)
local notation "cw" => generalCutOutputData_wellFormed data wf selection side
local notation "Class" => AffectedOriginalClass
  (MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf selection side)) childSelection

private abbrev anchor (c : Class) :=
  affectedAnchorBond (cw).linePathWellFormed (cw).parentAcyclic childSelection c
private def anchorStar (c : Class) : Definition73StarEdge F :=
  ⟨(anchor data wf selection side childSelection c).val.val,
    ((F).mem_starEdges _).mpr (Or.inl (anchor data wf selection side childSelection c).val.property)⟩

/-- The original maximal class read from the actual child's genuine bond anchor. -/
def originalClass (c : Class) : (M).MaximalOvSegment :=
  (M).maximalOvSegmentOf (outputOriginalStar data wf selection side
    (anchorStar data wf selection side childSelection c)).val

/-- Actual affected child classes whose original class was untouched by the parent. -/
abbrev ChildClassFamily :=
  {c : Class // ¬ OriginalClassAffected hp selection
    (originalClass data wf selection side childSelection c)}

private theorem canonical_bond_class {N : RawIncidence} (hN : N.LinePathWellFormed)
    (c : N.MaximalOvSegment) (b : OriginalBond (canonicalOriginalSegment hN c)) :
    N.maximalOvSegmentOf b.val.val = c := by
  have member : b.val.val ∈ c.val := by
    rw [← canonicalOriginalSegment_edges hN c]
    exact List.mem_toFinset.mpr ((mem_bondsInSegment _ b.val).mp b.property)
  exact (N.existsUnique_maximalOvSegment b.val.val).unique
    (N.mem_maximalOvSegmentOf b.val.val) member

/-- The forward actual child class reads back to the SAME original class. -/
theorem originalClass_affectedChildClass
    (c : NewlyAffectedClass data wf selection side childSelection) :
    originalClass data wf selection side childSelection
      (affectedChildClass data wf selection side childSelection c) = c.val.val := by
  let e := originalBondChildEquiv data wf selection side childSelection c
  let b := e.symm (anchor data wf selection side childSelection
    (affectedChildClass data wf selection side childSelection c))
  have label := originalBondChildEquiv_original data wf selection side childSelection c b
  have back : e b = anchor data wf selection side childSelection
      (affectedChildClass data wf selection side childSelection c) := e.apply_symm_apply _
  change (outputOriginalStar data wf selection side
    ⟨(e b).val.val, _⟩).val = b.val.val at label
  rw [back] at label
  change (outputOriginalStar data wf selection side
    (anchorStar data wf selection side childSelection
      (affectedChildClass data wf selection side childSelection c))).val = b.val.val at label
  change (M).maximalOvSegmentOf
    (outputOriginalStar data wf selection side
      (anchorStar data wf selection side childSelection
        (affectedChildClass data wf selection side childSelection c))).val = _
  rw [label]
  exact canonical_bond_class hp c.val.val b

private abbrev restriction := generalCutOutputRealization data wf selection side
private abbrev originalPort (p : (F).Port) : (M).Port :=
  ((restriction data wf selection side).portEquiv.symm p).val
private abbrev childName (a : (F).Atom) : (M).Atom :=
  (generalCutOutputAtomEquiv data wf selection side a).val
private abbrev anchorPort (c : Class) : (F).Port :=
  (cw).linePathWellFormed.bondOrientation.portOnSide
    (anchor data wf selection side childSelection c).val .bottom

private theorem inverse_port (p : (F).Port) :
    (M).portAtom (originalPort data wf selection side p) =
      childName data wf selection side ((F).portAtom p) ∧
    ((restriction data wf selection side).edgeEquiv.symm ((F).portEdge p)).val =
      (generalCutData data wf selection).incidence.portEdge
        (originalPort data wf selection side p) := by
  let r := restriction data wf selection side
  constructor
  · have same : (r.portEquiv.symm p).atom = r.atomEquiv.symm ((F).portAtom p) := by
      apply r.atomEquiv.injective
      rw [← r.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  · have same : (r.portEquiv.symm p).edge = r.edgeEquiv.symm ((F).portEdge p) := by
      apply r.edgeEquiv.injective
      rw [← r.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (congrArg Subtype.val same).symm

private theorem anchor_port_edge (c : Class) :
    (F).portEdge (anchorPort data wf selection side childSelection c) =
      (anchorStar data wf selection side childSelection c).val :=
  (cw).linePathWellFormed.bondOrientation.portEdge_portOnSide _ .bottom

private theorem anchor_port_original (c : ChildClassFamily data wf selection side childSelection) :
    (M).portEdge (originalPort data wf selection side
      (anchorPort data wf selection side childSelection c.val)) =
      (outputOriginalStar data wf selection side
        (anchorStar data wf selection side childSelection c.val)).val := by
  let label := outputOriginalStar data wf selection side
    (anchorStar data wf selection side childSelection c.val)
  have nonfixed : (M).edgeForm label.val ≠ .nonemptyEnd .fixed := by
    intro fixed
    have member := ((M).mem_starEdges label.val).mp label.property
    simp [fixed] at member
  let untouched : OriginalUntouchedStar hp selection :=
    ⟨⟨label.val, fun affected => c.property affected.2⟩, nonfixed⟩
  let whole := generalCutStarNamedEquiv hp ha selection ⟨Sum.inl untouched.val, untouched.property⟩
  have labels : label = generalCutStarEdgeEquiv hp ha selection whole := by
    apply Subtype.ext
    exact (generalCutStarEdgeEquiv_untouched hp ha selection untouched.val untouched.property).symm
  have named : ((restriction data wf selection side).edgeEquiv.symm
      (anchorStar data wf selection side childSelection c.val).val).val =
      generalCutEdgeNaming hp ha selection (Sum.inl untouched.val) := by
    cases side <;>
      exact congrArg Subtype.val ((generalCutStarEdgeEquiv hp ha selection).injective labels)
  apply (generalCutRaw_untouched_fiber hp ha selection untouched.val _).mp
  exact (inverse_port data wf selection side _).2.symm.trans
    ((congrArg (fun e => ((restriction data wf selection side).edgeEquiv.symm e).val)
      (anchor_port_edge data wf selection side childSelection c.val)).trans named)

private theorem reflect_same (c : ChildClassFamily data wf selection side childSelection)
    (p : (F).Port)
    (same : (F).SameMaximalOvSegment
      (anchorStar data wf selection side childSelection c.val).val ((F).portEdge p)) :
    (M).SameMaximalOvSegment
      (outputOriginalStar data wf selection side
        (anchorStar data wf selection side childSelection c.val)).val
      ((M).portEdge (originalPort data wf selection side p)) := by
  rw [← anchor_port_edge data wf selection side childSelection c.val] at same
  have whole := (restriction data wf selection side).sameMaximalOvSegment_reflect same
  rw [(inverse_port data wf selection side _).2,
    (inverse_port data wf selection side p).2] at whole
  have unaffected : ¬ OriginalClassAffected hp selection
      ((M).maximalOvSegmentOf ((M).portEdge (originalPort data wf selection side
        (anchorPort data wf selection side childSelection c.val)))) := by
    rw [anchor_port_original]
    exact c.property
  have original := (ActualNestedConsumedMask.cut_sameClass_iff hp ha selection _ _ unaffected).mp whole
  rwa [anchor_port_original] at original

private theorem canonical_atoms {N : RawIncidence} (hN : N.LinePathWellFormed) (e : N.Edge) :
    N.segmentAtoms (canonicalOriginalSegment hN (N.maximalOvSegmentOf e)).firstEdge = N.segmentAtoms e := by
  apply N.segmentAtoms_congr
  apply (canonicalOriginalSegment hN (N.maximalOvSegmentOf e)).sameMaximalOvSegment_firstEdge_of_mem
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact N.mem_maximalOvSegmentOf e

private theorem source_atom (c : ChildClassFamily data wf selection side childSelection)
    (a : (F).Atom) (incident : a ∈ (F).segmentAtoms
      (canonicalOriginalSegment (cw).linePathWellFormed c.val.val).firstEdge) :
    childName data wf selection side a ∈ (M).segmentAtoms
      (canonicalOriginalSegment hp (originalClass data wf selection side childSelection c.val)).firstEdge := by
  have anchorClass := canonical_bond_class (cw).linePathWellFormed c.val.val
    (anchor data wf selection side childSelection c.val)
  change (F).maximalOvSegmentOf
    (anchorStar data wf selection side childSelection c.val).val = c.val.val at anchorClass
  have childIncident : a ∈ (F).segmentAtoms
      (anchorStar data wf selection side childSelection c.val).val := by
    rw [← canonical_atoms (cw).linePathWellFormed, anchorClass]
    exact incident
  obtain ⟨p, atAtom, same⟩ := ((F).mem_segmentAtoms _ a).mp childIncident
  change childName data wf selection side a ∈ (M).segmentAtoms
    (canonicalOriginalSegment hp ((M).maximalOvSegmentOf _)).firstEdge
  rw [canonical_atoms]
  exact ((M).mem_segmentAtoms _ _).mpr ⟨originalPort data wf selection side p,
    (inverse_port data wf selection side p).1.trans (congrArg (childName data wf selection side) atAtom),
    reflect_same data wf selection side childSelection c p same⟩

private theorem child_selection_iff (a : (F).Atom) :
    childName data wf selection side a ∈ originalChildSelection data wf selection side childSelection ↔
      a ∈ childSelection := by
  refine Finset.mem_image.trans ⟨?_, fun h => ⟨a, h, rfl⟩⟩
  rintro ⟨b, chosen, same⟩
  have equal := (generalCutOutputAtomEquiv data wf selection side).injective (Subtype.ext same)
  exact equal ▸ chosen

/-- The inverse original affected witnesses are derived from actual child ports. -/
theorem originalClass_affected
    (c : ChildClassFamily data wf selection side childSelection) :
    OriginalClassAffected hp (originalChildSelection data wf selection side childSelection)
      (originalClass data wf selection side childSelection c.val) := by
  obtain ⟨⟨a, incidentA, chosen⟩, ⟨b, incidentB, outside⟩⟩ := c.val.property
  exact ⟨⟨childName data wf selection side a,
    source_atom data wf selection side childSelection c a incidentA,
    (child_selection_iff data wf selection side childSelection a).mpr chosen⟩,
    ⟨childName data wf selection side b,
    source_atom data wf selection side childSelection c b incidentB,
    fun h => outside ((child_selection_iff data wf selection side childSelection b).mp h)⟩⟩

/-- Inverse member of the SAME duplicate-free original union class carrier. -/
def originalNewClass (c : ChildClassFamily data wf selection side childSelection) :
    NewlyAffectedClass data wf selection side childSelection :=
  ⟨⟨originalClass data wf selection side childSelection c.val,
    Or.inr (originalClass_affected data wf selection side childSelection c)⟩, c.property⟩

private theorem inverse_childClass (c : ChildClassFamily data wf selection side childSelection) :
    childClass data wf selection side childSelection
      (originalNewClass data wf selection side childSelection c) = c.val.val := by
  let p := anchorPort data wf selection side childSelection c.val
  let label := outputOriginalStar data wf selection side
    (anchorStar data wf selection side childSelection c.val)
  have untouched : ¬ OriginalPortAffected hp selection (originalPort data wf selection side p) := by
    intro h
    apply c.property
    have affected := h.2
    rwa [anchor_port_original] at affected
  have form := (restriction data wf selection side).edgeForm_map
    ((restriction data wf selection side).edgeEquiv.symm ((F).portEdge p))
  rw [Equiv.apply_symm_apply, (inverse_port data wf selection side p).2] at form
  change (F).edgeForm ((F).portEdge p) =
    (generalCutRaw hp ha selection).edgeForm
      ((generalCutRaw hp ha selection).portEdge (originalPort data wf selection side p)) at form
  rw [generalCutRaw_portEdge_untouched hp ha selection _ untouched,
    generalCutRaw_untouched_edgeForm] at form
  change (F).edgeForm ((F).portEdge p) =
    (M).edgeForm ((M).portEdge (originalPort data wf selection side p)) at form
  rw [anchor_port_original, anchor_port_edge] at form
  have labelBond : (M).edgeForm label.val = .bond :=
    form.symm.trans (anchor data wf selection side childSelection c.val).val.property
  let b : OriginalBond (canonicalOriginalSegment hp
      (originalClass data wf selection side childSelection c.val)) :=
    ⟨⟨label.val, labelBond⟩, by
      apply (mem_bondsInSegment _ _).mpr
      apply List.mem_toFinset.mp
      rw [canonicalOriginalSegment_edges]
      exact (M).mem_maximalOvSegmentOf label.val⟩
  let mapped := originalBondChildEquiv data wf selection side childSelection
    (originalNewClass data wf selection side childSelection c) b
  let mappedStar : Definition73StarEdge F :=
    ⟨mapped.val.val, ((F).mem_starEdges _).mpr (Or.inl mapped.val.property)⟩
  have labels : outputOriginalStar data wf selection side mappedStar = label := by
    apply Subtype.ext
    exact originalBondChildEquiv_original data wf selection side childSelection
      (originalNewClass data wf selection side childSelection c) b
  have stars : mappedStar = anchorStar data wf selection side childSelection c.val := by
    apply (outputStarOriginalSubtypeEquiv data wf selection side).injective
    exact Subtype.ext labels
  have edges := congrArg Subtype.val stars
  exact (canonical_bond_class (cw).linePathWellFormed _ mapped).symm.trans
    ((congrArg (F).maximalOvSegmentOf edges).trans
      (canonical_bond_class (cw).linePathWellFormed c.val.val
        (anchor data wf selection side childSelection c.val)))

/-- Exact finite newly affected class-family alignment on either ACTUAL child. -/
def classEquiv : NewlyAffectedClass data wf selection side childSelection ≃
    ChildClassFamily data wf selection side childSelection where
  toFun c := ⟨affectedChildClass data wf selection side childSelection c, by
    rw [originalClass_affectedChildClass]
    exact c.property⟩
  invFun := originalNewClass data wf selection side childSelection
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact originalClass_affectedChildClass data wf selection side childSelection c
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact inverse_childClass data wf selection side childSelection c

/-- The family equivalence keeps the SAME original maximal-class label. -/
theorem classEquiv_original (c : NewlyAffectedClass data wf selection side childSelection) :
    originalClass data wf selection side childSelection
      (classEquiv data wf selection side childSelection c).val = c.val.val :=
  originalClass_affectedChildClass data wf selection side childSelection c

end
end Boltzmann.Molecule.ActualBothChildClassFamily
