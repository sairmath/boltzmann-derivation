module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourBoundaryPaths
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts

/-!
# Literal original bonds of the Stage 4 free complement

An actual new bond joins consecutive selected atoms of its original
maximal segment. Parent convexity forces those atoms to be consecutive
original atoms, so its two literal ports still belong to one original
bond. The unique Stage 4 boundary supplies that convexity internally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment OvSegment.AffectedSegmentPorts OvSegment.OriginalPortBridge OvSegment.OriginalCutIncidence
open OvSegment.OriginalCutArity OvSegment.AtomAncestor
open OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath OvSegment.GeneralCutArity
open Definition812OrderedCut Definition812OrderedCut.PortIndex
open MoleculeData.GeneralCutComponents

private theorem convex_original_cut_bond_ports
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (maximal : segment.IsMaximal)
    (nonempty : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (convex : ∀ a ∈ selection, ∀ b ∈ selection, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ selection)
    (edge : OriginalBondCutEdge hpath hacyclic segment maximal nonempty selection selected)
    (form : originalBondCutEdgeForm hpath hacyclic segment maximal nonempty selection selected edge = .bond)
    (parent child : OriginalBondPort segment)
    (parentIncident : originalBondCutPortEdge hpath hacyclic segment maximal nonempty selection selected parent = edge)
    (childIncident : originalBondCutPortEdge hpath hacyclic segment maximal nonempty selection selected child = edge)
    (parentSide : M.portSide parent.val = .bottom) (childSide : M.portSide child.val = .top) :
    M.portEdge parent.val = M.portEdge child.val ∧ M.edgeForm (M.portEdge parent.val) = .bond := by
  classical
  let indices := originalSelectedIndices hpath hacyclic segment maximal nonempty selection
  let hasIndex := originalSelectedIndices_nonempty hpath hacyclic segment maximal nonempty selection selected
  let coordinates := orderedOriginalBondPortEquiv hpath segment
  let parentIndex := coordinates.symm parent
  let childIndex := coordinates.symm child
  obtain ⟨p, q, fiber, _, pSide, qSide, pSelected, qSelected, ordered, between⟩ :=
    EdgeFormData.bond_ports_ordered indices hasIndex edge form
  have parentMember : parentIndex ∈ EdgeFormData.edgePorts indices hasIndex edge :=
    (EdgeFormData.mem_edgePorts_iff indices hasIndex edge parentIndex).mpr parentIncident
  have childMember : childIndex ∈ EdgeFormData.edgePorts indices hasIndex edge :=
    (EdgeFormData.mem_edgePorts_iff indices hasIndex edge childIndex).mpr childIncident
  rw [fiber, Finset.mem_insert, Finset.mem_singleton] at parentMember childMember
  have pIndexSide : Incidence.portSide parentIndex = .bottom :=
    (orderedOriginalBondPortEquiv_symm_side hpath segment parent).trans parentSide
  have qIndexSide : Incidence.portSide childIndex = .top :=
    (orderedOriginalBondPortEquiv_symm_side hpath segment child).trans childSide
  have parentEq : parentIndex = p := by
    rcases parentMember with equal | equal
    · exact equal
    · rw [equal, qSide] at pIndexSide
      cases pIndexSide
  have childEq : childIndex = q := by
    rcases childMember with equal | equal
    · rw [equal, pSide] at qIndexSide
      cases qIndexSide
    · exact equal
  have adjacent : q.val.1.val = p.val.1.val + 1 := by
    change p.val.1.val < q.val.1.val at ordered
    by_contra notAdjacent
    have gap : p.val.1.val + 1 < q.val.1.val := by omega
    let middle : Fin ((bondEdgesHighToLow segment).length + 1) :=
      ⟨p.val.1.val + 1, by have bound := q.val.1.isLt; omega⟩
    have first : p.val.1.val < middle.val := by simp only [middle]; omega
    have last : middle.val < q.val.1.val := gap
    have middleSelected : middle ∈ indices := by
      apply (mem_originalSelectedIndices hpath hacyclic segment maximal nonempty selection middle).mpr
      exact convex _ ((mem_originalSelectedIndices hpath hacyclic segment maximal nonempty selection p.val.1).mp pSelected)
        _ ((mem_originalSelectedIndices hpath hacyclic segment maximal nonempty selection q.val.1).mp qSelected)
        _ (transGen_parent_atomBondCountIndex_of_lt hpath hacyclic segment maximal nonempty p.val.1 middle first)
        (transGen_parent_atomBondCountIndex_of_lt hpath hacyclic segment maximal nonempty middle q.val.1 last)
    exact between middle middleSelected first last
  let original : Fin (bondEdgesHighToLow segment).length :=
    ⟨p.val.1.val, by have bound := q.val.1.isLt; omega⟩
  have pCoord : p = bondPortIndexEquiv _ (original, .bottom) := by
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext rfl
    · exact pSide
  have qCoord : q = bondPortIndexEquiv _ (original, .top) := by
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext adjacent
    · exact qSide
  have pOriginal : coordinates p = parent :=
    (congrArg coordinates parentEq).symm.trans (coordinates.apply_symm_apply parent)
  have qOriginal : coordinates q = child :=
    (congrArg coordinates childEq).symm.trans (coordinates.apply_symm_apply child)
  constructor
  · rw [← pOriginal, ← qOriginal, pCoord, qCoord]
    exact (orderedOriginalBondPortEquiv_edge hpath segment original .bottom).trans
      (orderedOriginalBondPortEquiv_edge hpath segment original .top).symm
  · obtain ⟨bond, equal⟩ := parent.property
    rw [equal]
    exact bond.val.property

/-- For an original parent-convex selection, the two literal ports of a
constructed bond still lie on the same original bond. This controls the
edge identity, not only the existence of an original parent path. -/
theorem p1218_generalCut_convex_bond_original_ports
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (selection : Finset M.Atom)
    (convex : ∀ a ∈ selection, ∀ b ∈ selection, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ selection)
    (p q : M.Port)
    (form : (generalCutIncidence hpath hacyclic selection).edgeForm
      ((generalCutIncidence hpath hacyclic selection).portEdge p) = .bond)
    (same : (generalCutIncidence hpath hacyclic selection).portEdge p =
      (generalCutIncidence hpath hacyclic selection).portEdge q)
    (bottom : M.portSide p = .bottom) (top : M.portSide q = .top) :
    M.portEdge p = M.portEdge q ∧ M.edgeForm (M.portEdge p) = .bond := by
  classical
  obtain ⟨original | ⟨edgeClass, localEdge⟩, named⟩ :=
    (generalCutEdgeNaming hpath hacyclic selection).surjective
      ((generalCutIncidence hpath hacyclic selection).portEdge p)
  · have first := (generalCutRaw_untouched_fiber hpath hacyclic selection original p).mp named.symm
    have second := (generalCutRaw_untouched_fiber hpath hacyclic selection original q).mp
      (same.symm.trans named.symm)
    refine ⟨first.trans second.symm, ?_⟩
    rw [first]
    exact (generalCutRaw_untouched_edgeForm hpath hacyclic selection original).symm.trans
      ((congrArg (generalCutIncidence hpath hacyclic selection).edgeForm named).trans form)
  · obtain ⟨parent, sameParent, parentIncident⟩ :=
      (generalCutRaw_affected_fiber hpath hacyclic selection edgeClass localEdge p).mp named.symm
    obtain ⟨child, sameChild, childIncident⟩ :=
      (generalCutRaw_affected_fiber hpath hacyclic selection edgeClass localEdge q).mp
        (same.symm.trans named.symm)
    have localForm := (congrArg (generalCutIncidence hpath hacyclic selection).edgeForm named).trans form
    rw [generalCutRaw_edgeForm_named] at localForm
    have ports := convex_original_cut_bond_ports hpath hacyclic
      (canonicalOriginalSegment hpath edgeClass.val)
      (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
      (AffectedSegmentPorts.affectedClass_atoms_nonempty hpath selection edgeClass) selection
      (AffectedSegmentPorts.affectedClass_selected_nonempty hpath selection edgeClass) convex
      localEdge localForm parent child parentIncident childIncident
      (by simpa only [sameParent] using bottom) (by simpa only [sameChild] using top)
    simpa only [sameParent, sameChild] using ports

/-- After a unique-boundary fixed cut, the two actual endpoint ports of
every free-output bond decode to one original bond with its literal edge. -/
theorem p1218_stageFour_free_bond_original_ports
    (data : MoleculeData) (wf : data.WellFormed)
    {hbond : data.incidence.BondOrientationWellFormed}
    (A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let ports := generalCutOutputPortEquiv data wf Aᶜ true
    ∀ p q : free.incidence.Port,
      free.incidence.edgeForm (free.incidence.portEdge p) = .bond →
      free.incidence.portEdge p = free.incidence.portEdge q →
      free.incidence.portSide p = .bottom → free.incidence.portSide q = .top →
      data.incidence.portEdge (ports p).val = data.incidence.portEdge (ports q).val ∧
        data.incidence.edgeForm (data.incidence.portEdge (ports p).val) = .bond := by
  intro free ports p q form same bottom top
  let R := generalCutOutputRealization data wf Aᶜ true
  have incident (r : free.incidence.Port) :
      free.incidence.portEdge r = R.edgeEquiv (R.portEquiv.symm r).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm r)
  have rawSame := congrArg Subtype.val (R.edgeEquiv.injective
    ((incident p).symm.trans (same.trans (incident q))))
  obtain ⟨_, _, forms, sides, _⟩ := p1218_actual_output_literal_decoders data wf Aᶜ true
  exact p1218_generalCut_convex_bond_original_ports wf.linePathWellFormed wf.parentAcyclic Aᶜ
    (p1218_stageFour_complement_parent_convex data.incidence hbond A boundary)
    (ports p).val (ports q).val ((forms p).symm.trans form) rawSame
    ((sides p).symm.trans bottom) ((sides q).symm.trans top)

end Boltzmann.Molecule.RawIncidence
