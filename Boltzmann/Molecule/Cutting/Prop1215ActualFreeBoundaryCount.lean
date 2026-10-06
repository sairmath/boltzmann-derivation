module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeAttachments

/-!
# Exact boundary bond counts in the actual convex free band

The literal convex bond embedding preserves both region endpoints. Every
original bond between retained regions lifts with the same two ports, so
its image under that embedding is exactly the original bond. Restricting
the embedding gives a bijection of the two boundary-bond finsets. Bond
multiplicities and original identities are retained, including parallel bonds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The actual convex free band's exact decoded regions have exactly
their original boundary-bond count, by a literal bond bijection. -/
theorem q1215_actual_free_convex_boundary_count
    (data : MoleculeData) (wf : data.WellFormed) (hbond : data.incidence.BondOrientationWellFormed)
    (A K Z : Finset data.incidence.Atom) (insideK : K ⊆ A) (insideZ : Z ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    let W := Finset.univ.filter (fun a => (atoms a).val ∈ Z)
    (free.incidence.udBondsBetween native B W).card = (data.incidence.udBondsBetween hbond K Z).card := by
  intro free native atoms B W
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  obtain ⟨bonds, parents, children, portReader⟩ := q1215_actual_free_convex_bond_embedding data wf hbond A convex
  have member_iff (b : free.incidence.BondEdge) :
      b ∈ free.incidence.udBondsBetween native B W ↔ bonds b ∈ M.udBondsBetween hbond K Z := by
    rw [free.incidence.ud_mem_udBondsBetween, M.ud_mem_udBondsBetween]
    have parentEq : (atoms (native.parentAtom b)).val = hbond.parentAtom (bonds b) := parents b
    have childEq : (atoms (native.childAtom b)).val = hbond.childAtom (bonds b) := children b
    simp only [B, W, Finset.mem_filter, Finset.mem_univ, true_and, parentEq, childEq]
  refine Finset.card_bij (fun b _ => bonds b) ?_ ?_ ?_
  · intro b member
    exact (member_iff b).mp member
  · intro b _ c _ equal
    exact bonds.injective equal
  · intro e member
    have ends : hbond.parentAtom e ∈ A ∧ hbond.childAtom e ∈ A := by
      rcases (M.ud_mem_udBondsBetween hbond K Z e).mp member with ⟨parent, child⟩ | ⟨parent, child⟩
      · exact ⟨insideK parent, insideZ child⟩
      · exact ⟨insideZ parent, insideK child⟩
    obtain ⟨b, bottom, _top, _parent, _child⟩ := p1218_actual_free_selected_bond data wf hbond A e ends.1 ends.2
    have original : bonds b = e := by
      apply Subtype.ext
      exact (portReader b).trans ((congrArg M.portEdge bottom).trans (hbond.portEdge_portOnSide e .bottom))
    refine ⟨b, (member_iff b).mpr ?_, original⟩
    exact original.symm ▸ member

end Boltzmann.Molecule.RawIncidence
