module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeBondEmbedding
public import Boltzmann.Molecule.CanonicalSelectedCutPortFiber

/-!
# Retained original bonds in an actual free output

When both endpoints of an original bond are selected, its literal opposite
ports still share their new cut edge. Original adjacent indices have no
intermediate selected index. The actual output port equivalence then lifts
both ports, and native arity proves that their common edge is a bond.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath
open OriginalSelectedAdjacentPorts CanonicalSelectedCutPortFiber
open MoleculeData.GeneralCutComponents

/-- Selected opposite ports on one original edge retain a common raw cut
edge, including when the containing maximal segment is affected. -/
theorem p1218_generalCut_selected_original_edge
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (p q : M.Port)
    (bottom : M.portSide p = .bottom) (top : M.portSide q = .top)
    (pSelected : M.portAtom p ∈ selection) (qSelected : M.portAtom q ∈ selection)
    (same : M.portEdge p = M.portEdge q) :
    (generalCutIncidence path acyclic selection).portEdge p =
      (generalCutIncidence path acyclic selection).portEdge q := by
  let segment := M.maximalOvSegmentOf (M.portEdge p)
  have pMember : M.portEdge p ∈ segment.val := M.mem_maximalOvSegmentOf _
  have qMember : M.portEdge q ∈ segment.val := same ▸ pMember
  have adjacent := (original_opposite_ports_same_edge_iff_adjacent path acyclic
    segment p q pMember qMember bottom top).mp same
  apply (selected_port_fiber_iff path acyclic selection segment p q
    pMember qMember bottom top pSelected qSelected).mpr
  exact ⟨by omega, fun middle below above => by omega⟩

/-- Every original bond with both endpoints selected has an actual native
free-output bond whose two literal ports and decoded endpoints are exactly
the original ones. No convexity or boundary condition is needed. -/
theorem p1218_actual_free_selected_bond
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (selection : Finset data.incidence.Atom) (e : data.incidence.BondEdge)
    (parentSelected : hbond.parentAtom e ∈ selection)
    (childSelected : hbond.childAtom e ∈ selection) :
    let free := generalCutOutputData data wf selection true
    let native := (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf selection true
    let ports := generalCutOutputPortEquiv data wf selection true
    ∃ b : free.incidence.BondEdge,
      (ports (native.portOnSide b .bottom)).val = hbond.portOnSide e .bottom ∧
      (ports (native.portOnSide b .top)).val = hbond.portOnSide e .top ∧
      (atoms (native.parentAtom b)).val = hbond.parentAtom e ∧
      (atoms (native.childAtom b)).val = hbond.childAtom e := by
  classical
  intro free native atoms ports
  let R := generalCutOutputRealization data wf selection true
  let path := (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
  let p := hbond.portOnSide e .bottom
  let q := hbond.portOnSide e .top
  let parent := ports.symm ⟨p, by exact decide_eq_true parentSelected⟩
  let child := ports.symm ⟨q, by exact decide_eq_true childSelected⟩
  have parentDecode : (ports parent).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
  have childDecode : (ports child).val = q := congrArg Subtype.val (ports.apply_symm_apply _)
  obtain ⟨_, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf selection true
  have bottom : free.incidence.portSide parent = .bottom :=
    (sides parent).trans ((congrArg data.incidence.portSide parentDecode).trans
      (hbond.portSide_portOnSide e .bottom))
  have top : free.incidence.portSide child = .top :=
    (sides child).trans ((congrArg data.incidence.portSide childDecode).trans
      (hbond.portSide_portOnSide e .top))
  have rawSame := p1218_generalCut_selected_original_edge wf.linePathWellFormed wf.parentAcyclic
    selection p q (hbond.portSide_portOnSide e .bottom) (hbond.portSide_portOnSide e .top)
    parentSelected childSelected
    ((hbond.portEdge_portOnSide e .bottom).trans (hbond.portEdge_portOnSide e .top).symm)
  have incident (r : free.incidence.Port) :
      free.incidence.portEdge r = R.edgeEquiv (R.portEquiv.symm r).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm r)
  have retainedSame : (R.portEquiv.symm parent).edge = (R.portEquiv.symm child).edge := by
    apply Subtype.ext
    change (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).portEdge (ports parent).val =
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).portEdge (ports child).val
    rw [parentDecode, childDecode]
    exact rawSame
  have same : free.incidence.portEdge parent = free.incidence.portEdge child :=
    (incident parent).trans ((congrArg R.edgeEquiv retainedSame).trans (incident child).symm)
  have form : free.incidence.edgeForm (free.incidence.portEdge parent) = .bond := by
    apply path.edgeForm_eq_bond_of_bottom_top_incidence
      ((free.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨parent, rfl, bottom, rfl⟩)
      ((free.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨child, rfl, top, same.symm⟩)
  let b : free.incidence.BondEdge := ⟨free.incidence.portEdge parent, form⟩
  have nativeParent : parent = native.portOnSide b .bottom := native.eq_portOnSide b .bottom rfl bottom
  have nativeChild : child = native.portOnSide b .top := native.eq_portOnSide b .top same.symm top
  refine ⟨b, nativeParent ▸ parentDecode, nativeChild ▸ childDecode, ?_, ?_⟩
  · exact (owner (native.portOnSide b .bottom)).symm.trans
      (congrArg data.incidence.portAtom (nativeParent ▸ parentDecode))
  · exact (owner (native.portOnSide b .top)).symm.trans
      (congrArg data.incidence.portAtom (nativeChild ▸ childDecode))

/-- For a unique-boundary fixed cut, the same literal native bond embedding
has image exactly the original bonds whose two endpoints remain. -/
theorem p1218_stageFour_free_bond_embedding_range
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let ports := generalCutOutputPortEquiv data wf Aᶜ true
    ∃ bonds : free.incidence.BondEdge ↪ data.incidence.BondEdge,
      (∀ b, (atoms (native.parentAtom b)).val = hbond.parentAtom (bonds b)) ∧
      (∀ b, (atoms (native.childAtom b)).val = hbond.childAtom (bonds b)) ∧
      (∀ b, (bonds b).val = data.incidence.portEdge (ports (native.portOnSide b .bottom)).val) ∧
      (∀ original, (∃ b, bonds b = original) ↔
        hbond.parentAtom original ∈ Aᶜ ∧ hbond.childAtom original ∈ Aᶜ) := by
  classical
  intro free native atoms ports
  obtain ⟨bonds, parents, children, literal⟩ := p1218_stageFour_free_bond_embedding data wf hbond A boundary
  refine ⟨bonds, parents, children, literal, ?_⟩
  intro original
  constructor
  · rintro ⟨b, rfl⟩
    rw [← parents, ← children]
    exact ⟨of_decide_eq_true (atoms (native.parentAtom b)).property,
      of_decide_eq_true (atoms (native.childAtom b)).property⟩
  · rintro ⟨parent, child⟩
    obtain ⟨b, bottom, _, _, _⟩ := p1218_actual_free_selected_bond data wf hbond Aᶜ original parent child
    refine ⟨b, Subtype.ext ?_⟩
    rw [literal]
    change data.incidence.portEdge (ports (native.portOnSide b .bottom)).val = original.val
    rw [bottom]
    exact hbond.portEdge_portOnSide original .bottom

end Boltzmann.Molecule.RawIncidence
