module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts

/-!
# No atom-free edges in the second actual outputs

The first fixed output contains no empty edge because the actual component
allocation puts every empty edge on the free side. The next general cut
creates no empty edge. Both its standalone outputs therefore have a port
on every edge; none is omitted by an owned-port analysis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath OvSegment.GeneralCutLayers
open MoleculeData.GeneralCutComponents

private theorem output_edge_form (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) :
    let N := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection
    let output := generalCutOutputData data wf selection side
    let edges := generalCutOutputEdgeEquiv data wf selection side
    ∀ e, output.incidence.edgeForm e = N.edgeForm (edges e).val := by
  let output := generalCutOutputData data wf selection side
  let edges := generalCutOutputEdgeEquiv data wf selection side
  let R := generalCutOutputRealization data wf selection side
  change ∀ e : output.incidence.Edge, output.incidence.edgeForm e =
    (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).edgeForm
      (edges e).val
  intro e
  have form := R.edgeForm_map (R.edgeEquiv.symm e)
  change output.incidence.edgeForm (R.edgeEquiv (R.edgeEquiv.symm e)) =
    (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).edgeForm
      (edges e).val at form
  rwa [Equiv.apply_symm_apply] at form

/-- The literal first fixed output has no empty edge, including when its
atom carrier is empty. Every original atom-free edge was allocated free. -/
theorem p1218_stageFour_fixed_output_no_empty
    (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    ∀ e : F.incidence.Edge, F.incidence.edgeForm e ≠ .emptyEnd := by
  classical
  let F := generalCutOutputData data wf Sᶜ false
  let edges := generalCutOutputEdgeEquiv data wf Sᶜ false
  change ∀ e : F.incidence.Edge, F.incidence.edgeForm e ≠ .emptyEnd
  intro e empty
  have rawEmpty := (output_edge_form data wf Sᶜ false e).symm.trans empty
  have free := generalCutEdgeFree_of_emptyEnd data wf Sᶜ (edges e).val rawEmpty
  have selected := (edges e).property
  exact Bool.false_ne_true (selected.symm.trans (decide_eq_true free))

/-- Every edge of either second actual standalone output has an actual
owned port. The second cut is performed only on the first fixed output,
so no atom-free edge from the first free output can reappear here. -/
theorem p1218_stageFour_second_output_edges_have_ports
    (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom)
    (T : Finset (generalCutOutputData data wf Sᶜ false).incidence.Atom)
    (side : Bool) :
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let G := generalCutOutputData F wfF T side
    G.incidence.emptyEndEdges = ∅ ∧ Function.Surjective G.incidence.portEdge := by
  classical
  let F := generalCutOutputData data wf Sᶜ false
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  let G := generalCutOutputData F wfF T side
  let wfG := generalCutOutputData_wellFormed F wfF T side
  let edges := generalCutOutputEdgeEquiv F wfF T side
  have noEmpty (e : G.incidence.Edge) : G.incidence.edgeForm e ≠ .emptyEnd := by
    intro empty
    have rawEmpty := (output_edge_form F wfF T side e).symm.trans empty
    obtain ⟨original, originalEmpty, _⟩ := generalCut_emptyEnd_inherited
      wfF.linePathWellFormed wfF.parentAcyclic T (edges e).val rawEmpty
    exact p1218_stageFour_fixed_output_no_empty data wf S original originalEmpty
  constructor
  · apply Finset.eq_empty_of_forall_notMem
    intro e member
    exact noEmpty e ((G.incidence.mem_emptyEndEdges e).mp member)
  · intro e
    have positive : 0 < (G.incidence.portsOfEdge e).card := by
      cases form : G.incidence.edgeForm e with
      | bond => rw [wfG.bondsHaveTwoPorts e form]; omega
      | nonemptyEnd status => rw [wfG.nonemptyEndsHaveOnePort e status form]; omega
      | emptyEnd => exact False.elim (noEmpty e form)
    obtain ⟨p, incident⟩ := Finset.card_pos.mp positive
    exact ⟨p, (G.incidence.mem_portsOfEdge e p).mp incident⟩

end Boltzmann.Molecule.RawIncidence
